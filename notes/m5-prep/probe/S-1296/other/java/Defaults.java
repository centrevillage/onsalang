// S-1296: the default values of the elements of a new array in Java.
import java.util.function.IntUnaryOperator;

public class Defaults {
  enum Mode { OFF, LOW, HIGH }
  record Mix(float gain, boolean on, int n) {}

  public static void main(String[] args) {
    float[] f = new float[2];
    boolean[] b = new boolean[2];
    char[] c = new char[2];
    Mode[] m = new Mode[2];
    Mix[] x = new Mix[2];
    IntUnaryOperator[] p = new IntUnaryOperator[2];
    System.out.println("float " + f[1] + " (bits " + Float.floatToRawIntBits(f[1]) + "), boolean " + b[1] + ", char " + (int) c[1]);
    System.out.println("enum " + m[1] + ", record " + x[1] + ", function " + p[1]);
    try {
      p[1].applyAsInt(1);
    } catch (NullPointerException e) {
      System.out.println("call through the null element: NullPointerException");
    }
  }
}
