// S-1344 probe: Java's Math.ulp and Math against StrictMath (fdlibm) on a sweep
public class Ulp {
  public static void main(String[] a) {
    System.out.println(System.getProperty("java.version"));
    System.out.println("Math.ulp(1.0f) = " + Math.ulp(1.0f) + ", Math.ulp(0.0f) = " + Math.ulp(0.0f) + ", Math.ulp(-0.0f) = " + Math.ulp(-0.0f));
    System.out.println("Math.nextUp(-0.0f) = " + Math.nextUp(-0.0f) + ", Math.nextUp(Float.MAX_VALUE) = " + Math.nextUp(Float.MAX_VALUE));
    int ds = 0, dt = 0, de = 0, dp = 0, n = 0;
    for (double x = -7.0; x <= 7.0; x += 1e-4) {
      n++;
      if (Math.sin(x) != StrictMath.sin(x)) ds++;
      if (Math.tanh(x) != StrictMath.tanh(x)) dt++;
      if (Math.exp(x) != StrictMath.exp(x)) de++;
      if (Math.pow(1.7, x) != StrictMath.pow(1.7, x)) dp++;
    }
    System.out.println("Math vs StrictMath on -7..7 step 1e-4 (" + n + " points): sin " + ds + ", tanh " + dt + ", exp " + de + ", pow(1.7, x) " + dp + " differ");
  }
}
