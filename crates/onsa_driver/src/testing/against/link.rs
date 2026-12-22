//! The computer's end of the line to `runtime/c/harness/onsa_harness.c`: one request at a time, asked again
//! when its reply is damaged or lost. The board does not run a request twice.

use std::io::{Read, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

const WAIT: Duration = Duration::from_secs(2);
const TRIES: u32 = 5;

#[derive(Clone, Copy)]
pub(super) enum Request {
    Hello = 1,
    Flow,
    Init,
    Process,
    Reset,
}

/// Why there is no reply.
#[derive(Debug)]
pub(super) enum Stop {
    /// The program behind the line ended: the C under test stopped it.
    Gone(String),
    /// The line or the harness is at fault, so nothing is known about the C under test.
    Line(String),
}

pub(super) struct Link {
    command: String,
    child: Child,
    to: Option<ChildStdin>,
    from: Receiver<Vec<u8>>,
    seq: u8,
    pub sent: usize,
    pub received: usize,
    pub again: usize,
}

impl Link {
    pub fn open(command: &str) -> Result<Link, String> {
        let (child, to, from) = start(command, Stdio::inherit())?;
        Ok(Link { command: command.into(), child, to, from, seq: 0, sent: 0, received: 0, again: 0 })
    }

    /// After [`Stop::Gone`]. The first run has shown the program's own messages.
    pub fn reopen(&mut self) -> Result<(), Stop> {
        self.close();
        (self.child, self.to, self.from) = start(&self.command, Stdio::null()).map_err(Stop::Line)?;
        Ok(())
    }

    /// End the program: closing its input is the polite way.
    fn close(&mut self) -> String {
        self.to = None;
        let limit = Instant::now() + Duration::from_secs(1);
        while Instant::now() < limit {
            if let Ok(Some(status)) = self.child.try_wait() {
                return status.to_string();
            }
            std::thread::sleep(Duration::from_millis(1));
        }
        // A shell pipeline may still hold both ends of the line.
        #[cfg(unix)]
        let _ = Command::new("/bin/kill").args(["-KILL", &format!("-{}", self.child.id())]).status();
        let _ = self.child.kill();
        let _ = self.child.wait();
        "closed the line".into()
    }

    pub fn call(&mut self, request: Request, payload: &[u8]) -> Result<Vec<u8>, Stop> {
        self.seq = self.seq.wrapping_add(1);
        let mut message = vec![request as u8, self.seq];
        message.extend(payload);
        message.extend(crc32(&message).to_le_bytes());
        // A new conversation first ends what an earlier one may have left on the line.
        let mut wire = if matches!(request, Request::Hello) { vec![0] } else { vec![] };
        encode(&message, &mut wire);
        for n in 0..TRIES {
            self.again += usize::from(n > 0);
            self.sent += wire.len();
            let to = self.to.as_mut().expect("an open line");
            if to.write_all(&wire).and_then(|()| to.flush()).is_err() {
                return Err(Stop::Gone(self.close()));
            }
            let limit = Instant::now() + WAIT;
            // A reply to an earlier request may still be on the line.
            loop {
                let frame = match self.from.recv_timeout(limit.saturating_duration_since(Instant::now())) {
                    Ok(frame) => frame,
                    Err(RecvTimeoutError::Timeout) => break,
                    Err(RecvTimeoutError::Disconnected) => return Err(Stop::Gone(self.close())),
                };
                self.received += frame.len() + 1;
                let Some(reply) = decode(&frame).and_then(checked) else { break };
                if reply[1] != self.seq {
                    continue;
                }
                if reply[0] == request as u8 | 0x80 {
                    return Ok(reply[2..].to_vec());
                }
                return Err(Stop::Line(match reply[..] {
                    [0xff, _, error, ..] => format!("the harness refused a request (error {error})"),
                    _ => format!("`{}` does not answer as a harness", self.command),
                }));
            }
        }
        Err(Stop::Line(format!("no reply to {TRIES} requests")))
    }
}

impl Drop for Link {
    fn drop(&mut self) {
        self.close();
    }
}

type Program = (Child, Option<ChildStdin>, Receiver<Vec<u8>>);

fn start(command: &str, stderr: Stdio) -> Result<Program, String> {
    let (shell, flag) = if cfg!(windows) { ("cmd", "/C") } else { ("sh", "-c") };
    let mut cmd = Command::new(shell);
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut cmd, 0);
    let mut child = cmd
        .args([flag, command])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(stderr)
        .spawn()
        .map_err(|e| format!("cannot run `{command}`: {e}"))?;
    let mut out = child.stdout.take().expect("a piped output");
    let (to, from) = channel();
    std::thread::spawn(move || {
        let (mut buf, mut frame) = ([0; 4096], Vec::new());
        while let Ok(n @ 1..) = out.read(&mut buf) {
            for &b in &buf[..n] {
                if b != 0 {
                    frame.push(b);
                } else if to.send(std::mem::take(&mut frame)).is_err() {
                    return;
                }
            }
        }
    });
    let stdin = child.stdin.take();
    Ok((child, stdin, from))
}

fn crc32(bytes: &[u8]) -> u32 {
    !bytes
        .iter()
        .fold(!0, |c, &b| (0..8).fold(c ^ u32::from(b), |c, _| (c >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(c & 1))))
}

fn checked(mut message: Vec<u8>) -> Option<Vec<u8>> {
    let at = message.len().checked_sub(4).filter(|&n| n >= 2)?;
    let crc = u32::from_le_bytes(message[at..].try_into().unwrap());
    message.truncate(at);
    (crc32(&message) == crc).then_some(message)
}

/// COBS and the zero byte that ends a message.
fn encode(message: &[u8], out: &mut Vec<u8>) {
    // The zero after the last byte is only implied, so no block follows a full one that ends the message.
    let mut rest = message;
    loop {
        let n = rest.iter().take(254).position(|&b| b == 0).unwrap_or(rest.len().min(254));
        out.push(n as u8 + 1);
        out.extend(&rest[..n]);
        if n == rest.len() {
            break;
        }
        rest = &rest[n + usize::from(n < 254)..];
    }
    out.push(0);
}

fn decode(mut frame: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(frame.len());
    while let Some((&code, rest)) = frame.split_first() {
        let n = usize::from(code).checked_sub(1).filter(|&n| n <= rest.len())?;
        out.extend(&rest[..n]);
        frame = &rest[n..];
        if code != 0xff && !frame.is_empty() {
            out.push(0);
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn messages_survive_the_line() {
        let long: Vec<u8> = (0..1500u32).map(|i| (i * 7 % 256) as u8).collect();
        let ones = vec![1; 1024];
        let mut messages = vec![vec![], vec![0], vec![0, 0], vec![1, 0], vec![0, 1], long];
        messages.extend([253, 254, 255, 508, 509].map(|n| ones[..n].to_vec()));
        messages.extend([253, 254, 255].map(|n| [&ones[..n], &[0]].concat()));
        for m in messages {
            let mut wire = Vec::new();
            encode(&m, &mut wire);
            assert_eq!(wire.iter().filter(|&&b| b == 0).count(), 1);
            assert_eq!(wire.pop(), Some(0));
            assert_eq!(decode(&wire).unwrap(), m);
        }
        assert_eq!(decode(&[5, 1]), None);
        // The check value of CRC-32.
        assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
        assert_eq!(checked(vec![1, 2, 3, 0, 0, 0, 0]), None);
    }
}
