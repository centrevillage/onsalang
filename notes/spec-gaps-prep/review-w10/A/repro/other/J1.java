public class J1 {
  record Env(float attack, float release) {}
  static float env(float gate, Env e) { return gate * e.attack() + e.release(); }
  public static void main(String[] a) {
    System.out.println(env(1f, new Env(0.05f, 0.2f)));  // record の構築も位置だけ
  }
}
