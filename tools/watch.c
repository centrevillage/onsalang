/* The resident part of tools/watch.py (X-30, rules/common.md 3.2); `watch.py start` builds it and starts it:

     watch <lock> <log> <limit_mb> <floor_mb> <critical> <level> <every> <interval_ms> <root>...

   Every interval_ms (a round) it reads the memory the system has free (kern.memorystatus_level, a percent) and its
   pressure (kern.memorystatus_vm_pressure_level: 1 normal, 2 warn, 4 critical). While the free memory is under
   `level` or the pressure is warn or over, each round, and else every `every` rounds, it reads the footprint (the
   resident and the compressed memory, proc_pid_rusage) of each process of this user (the most of its work: a
   round that does not read them costs a thousandth of one that does). It stops by SIGKILL a process of the roots
   that is over limit_mb, and, while the pressure is at `critical` or over, the largest process of the roots over
   floor_mb (one a round). A process is of the roots when its
   executable is under a root, or when it is one of TOOL (Python, a compiler, a linker) and its working
   directory or one of its arguments is under a root. Each stop is a line of the log.
   It holds an flock on the lock while it runs and writes its pid there; a second one exits 0 at once.
   It calls no other program and allocates nothing in its loop, so that it weighs on the machine as little as
   it can (about 1 MB; X-30 has the CPU it takes). */
#include <fcntl.h>
#include <libproc.h>
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/sysctl.h>
#include <time.h>
#include <unistd.h>

#define MAX_PIDS 16384
#define MAX_ROOTS 8
#define CACHE 256      /* the processes over a limit already looked at: (pid, start) and whether of the roots */
#define SHOWN 400      /* the bytes of the arguments a line of the log shows */

static const char *const TOOL[] = {"python", "Python", "rustc", "cargo", "clang", "gcc", "cc", "ld", "lld",
                                   "rust-lld", NULL}; /* prefixes of the executable's name */
static int pids[MAX_PIDS];
static const char *roots[MAX_ROOTS];
static size_t root_len[MAX_ROOTS];
static int nroots, log_fd;
static char *args_buf;
static size_t args_max;
static struct {
    pid_t pid;
    uint64_t start;
    int ours;
} cache[CACHE];
static int cache_next;

/* Whether `path` is a root or under one. */
static int under(const char *path) {
    for (int i = 0; i < nroots; i++)
        if (strncmp(path, roots[i], root_len[i]) == 0 && (path[root_len[i]] == '/' || path[root_len[i]] == 0))
            return 1;
    return 0;
}

/* Whether an argument names a place under a root: as written (in an option too, `--out-dir=…`), or resolved
   (a path through a link to a root). */
static int arg_under(const char *arg) {
    char real[PATH_MAX];
    for (int i = 0; i < nroots; i++)
        for (const char *s = strstr(arg, roots[i]); s; s = strstr(s + 1, roots[i]))
            if (s[root_len[i]] == '/' || s[root_len[i]] == 0)
                return 1;
    return arg[0] == '/' && realpath(arg, real) && under(real);
}

static int is_tool(const char *exe) {
    const char *name = strrchr(exe, '/');
    name = name ? name + 1 : exe;
    for (int i = 0; TOOL[i]; i++)
        if (strncmp(name, TOOL[i], strlen(TOOL[i])) == 0)
            return 1;
    return 0;
}

static void cwd_of(pid_t pid, char *out, size_t size) {
    struct proc_vnodepathinfo v;
    out[0] = 0;
    if (proc_pidinfo(pid, PROC_PIDVNODEPATHINFO, 0, &v, sizeof v) == (int)sizeof v)
        snprintf(out, size, "%s", v.pvi_cdir.vip_path);
}

/* The arguments of `pid` (KERN_PROCARGS2: argc, the executable, then the arguments) joined by spaces into
   `shown` (cut at its size); whether one of them is under a root. */
static int args_of(pid_t pid, char *shown, size_t size) {
    int mib[3] = {CTL_KERN, KERN_PROCARGS2, pid}, argc, hit = 0;
    size_t len = args_max, at = 0;
    shown[0] = 0;
    if (sysctl(mib, 3, args_buf, &len, NULL, 0) != 0 || len <= sizeof argc)
        return 0;
    memcpy(&argc, args_buf, sizeof argc);
    char *p = args_buf + sizeof argc, *end = args_buf + len;
    p += strnlen(p, (size_t)(end - p));
    while (p < end && *p == 0)
        p++;
    for (int i = 0; i < argc && p < end; i++) {
        size_t n = strnlen(p, (size_t)(end - p));
        if (p + n >= end)
            break;
        hit |= arg_under(p);
        if (at + 1 < size)
            at += (size_t)snprintf(shown + at, size - at, "%s%s", at ? " " : "", p);
        if (at >= size)
            at = size - 1;
        p += n + 1;
    }
    return hit;
}

static int decide(pid_t pid) {
    char exe[PROC_PIDPATHINFO_MAXSIZE], cwd[PATH_MAX], shown[SHOWN];
    if (proc_pidpath(pid, exe, sizeof exe) <= 0)
        return 0;
    if (under(exe))
        return 1;
    if (!is_tool(exe))
        return 0;
    cwd_of(pid, cwd, sizeof cwd);
    return under(cwd) || args_of(pid, shown, sizeof shown);
}

static int ours(pid_t pid, uint64_t start) {
    for (int i = 0; i < CACHE; i++)
        if (cache[i].pid == pid && cache[i].start == start)
            return cache[i].ours;
    int r = decide(pid);
    cache[cache_next].pid = pid;
    cache[cache_next].start = start;
    cache[cache_next].ours = r;
    cache_next = (cache_next + 1) % CACHE;
    return r;
}

static void stamp(char *out, size_t size) {
    time_t t = time(NULL);
    struct tm tm;
    localtime_r(&t, &tm);
    strftime(out, size, "%Y-%m-%dT%H:%M:%S", &tm);
}

static void stop(pid_t pid, uint64_t footprint, const char *why) {
    char exe[PROC_PIDPATHINFO_MAXSIZE] = "", cwd[PATH_MAX], shown[SHOWN], when[32];
    proc_pidpath(pid, exe, sizeof exe);
    cwd_of(pid, cwd, sizeof cwd);
    args_of(pid, shown, sizeof shown);
    int killed = kill(pid, SIGKILL) == 0;
    stamp(when, sizeof when);
    dprintf(log_fd, "%s %s pid %d %.1f GB (%s) exe %s cwd %s args %s\n", when, killed ? "killed" : "could not kill",
            (int)pid, (double)footprint / (1 << 30), why, exe, cwd, shown);
}

int main(int argc, char **argv) {
    if (argc < 10) {
        fprintf(stderr, "usage: watch <lock> <log> <limit_mb> <floor_mb> <critical> <level> <every> <interval_ms> "
                        "<root>...\n");
        return 2;
    }
    int lock = open(argv[1], O_RDWR | O_CREAT, 0644);
    if (lock < 0)
        return 2;
    if (flock(lock, LOCK_EX | LOCK_NB) != 0)
        return 0; /* another one runs */
    if (ftruncate(lock, 0) != 0)
        return 2;
    dprintf(lock, "%d\n", (int)getpid());
    log_fd = open(argv[2], O_WRONLY | O_APPEND | O_CREAT, 0644);
    if (log_fd < 0)
        return 2;
    uint64_t limit = strtoull(argv[3], NULL, 10) << 20, floor_ = strtoull(argv[4], NULL, 10) << 20;
    int critical = atoi(argv[5]), level_under = atoi(argv[6]), every = atoi(argv[7]);
    long interval = atol(argv[8]);
    for (int i = 9; i < argc && nroots < MAX_ROOTS; i++) {
        roots[nroots] = argv[i];
        root_len[nroots++] = strlen(argv[i]);
    }
    int mib[2] = {CTL_KERN, KERN_ARGMAX}, argmax = 0;
    size_t len = sizeof argmax;
    if (sysctl(mib, 2, &argmax, &len, NULL, 0) != 0 || argmax <= 0)
        argmax = 1 << 20;
    args_max = (size_t)argmax;
    if (!(args_buf = malloc(args_max)))
        return 2;
    signal(SIGHUP, SIG_IGN);
    char when[32];
    stamp(when, sizeof when);
    dprintf(log_fd,
            "%s started pid %d (over %s MB; at pressure %d, the largest over %s MB; a round of %ld ms, reading the "
            "processes each round under %d%% free or at pressure 2, else every %d rounds)\n",
            when, (int)getpid(), argv[3], critical, argv[4], interval, level_under, every);
    struct timespec pause = {interval / 1000, (interval % 1000) * 1000000};
    pid_t self = getpid();
    char why[64];
    for (long round = 0;; round++, nanosleep(&pause, NULL)) {
        int level = 0, free_ = 0;
        len = sizeof level;
        sysctlbyname("kern.memorystatus_vm_pressure_level", &level, &len, NULL, 0);
        len = sizeof free_;
        sysctlbyname("kern.memorystatus_level", &free_, &len, NULL, 0);
        if (free_ >= level_under && level < 2 && round % (every > 0 ? every : 1) != 0)
            continue;
        int n = proc_listallpids(pids, (int)sizeof pids);
        pid_t largest = 0;
        uint64_t largest_fp = 0;
        for (int i = 0; i < n && i < MAX_PIDS; i++) {
            struct rusage_info_v0 ru;
            if (pids[i] <= 1 || pids[i] == self ||
                proc_pid_rusage(pids[i], RUSAGE_INFO_V0, (rusage_info_t *)&ru) != 0)
                continue; /* another user's (root's) process is not read */
            uint64_t fp = ru.ri_phys_footprint;
            if (fp > limit && ours(pids[i], ru.ri_proc_start_abstime)) {
                snprintf(why, sizeof why, "over %s MB", argv[3]);
                stop(pids[i], fp, why);
            } else if (level >= critical && fp > floor_ && fp > largest_fp && ours(pids[i], ru.ri_proc_start_abstime)) {
                largest = pids[i];
                largest_fp = fp;
            }
        }
        if (largest) {
            snprintf(why, sizeof why, "the largest over %s MB at pressure %d", argv[4], level);
            stop(largest, largest_fp, why);
        }
    }
}
