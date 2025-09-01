import java.io.*;
import java.math.BigInteger;
import java.util.*;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

public class main {

    private static class BigRational {
        BigInteger num;
        BigInteger den;
        BigRational(BigInteger num, BigInteger den) {
            if (den.signum() == 0) throw new ArithmeticException("Zero denominator");
            if (den.signum() < 0) {
                num = num.negate();
                den = den.negate();
            }
            BigInteger g = num.gcd(den);
            if (!g.equals(BigInteger.ONE)) {
                num = num.divide(g);
                den = den.divide(g);
            }
            this.num = num;
            this.den = den;
        }
        static BigRational of(long v){ return new BigRational(BigInteger.valueOf(v), BigInteger.ONE); }
        static BigRational of(BigInteger v){ return new BigRational(v, BigInteger.ONE); }
        BigRational add(BigRational o){
            BigInteger n = num.multiply(o.den).add(o.num.multiply(den));
            BigInteger d = den.multiply(o.den);
            return new BigRational(n,d);
        }
        BigRational multiply(BigRational o){
            return new BigRational(num.multiply(o.num), den.multiply(o.den));
        }
    }

    private static class Point {
        BigInteger x, y;
        Point(BigInteger x, BigInteger y){ this.x = x; this.y = y; }
    }

    public static void main(String[] args) throws Exception {
        String input = readAll(System.in).trim();
        if (input.isEmpty()) {
            System.out.println("No input provided. Paste the JSON or redirect from file.");
            return;
        }

        Pattern nkPattern = Pattern.compile("\"keys\"\\s*:\\s*\\{[^}]*?\"n\"\\s*:\\s*(\\d+)\\s*,\\s*\"k\"\\s*:\\s*(\\d+)");
        Matcher mNK = nkPattern.matcher(input);
        if (!mNK.find()) {
            System.out.println("Failed to parse keys.n / keys.k");
            return;
        }
        int n = Integer.parseInt(mNK.group(1));
        int k = Integer.parseInt(mNK.group(2));
        int degree = k - 1;

        Pattern pointPattern = Pattern.compile("\"(\\d+)\"\\s*:\\s*\\{\\s*\"base\"\\s*:\\s*\"(\\d+)\"\\s*,\\s*\"value\"\\s*:\\s*\"([0-9A-Za-z]+)\"\\s*}");
        Matcher pm = pointPattern.matcher(input);
        List<Point> points = new ArrayList<>();
        while (pm.find()) {
            BigInteger x = new BigInteger(pm.group(1));
            int base = Integer.parseInt(pm.group(2));
            String val = pm.group(3);
            BigInteger y = parseInBase(val, base);
            points.add(new Point(x,y));
        }
        if (points.size() < k) {
            System.out.println("Need at least k points, have " + points.size());
            return;
        }
        points.sort(Comparator.comparing(p -> p.x));

        System.out.println("Parsed Points (x -> y decimal):");
        for (Point p : points) System.out.println(p.x + " -> " + p.y);
        System.out.println();

        List<BigInteger> solutionHighLow = solve(points, k);
        if (solutionHighLow == null) {
            System.out.println("No consistent integer-coefficient polynomial of degree " + degree + " found.");
            return;
        }
        printResult(degree, solutionHighLow, points);
    }

    private static List<BigInteger> solve(List<Point> points, int k){
        int total = points.size();
        int[] idx = new int[k];
        for (int i=0;i<k;i++) idx[i]=i;
        int degree = k - 1;
        do {
            List<Point> subset = new ArrayList<>();
            for (int i : idx) subset.add(points.get(i));
            List<BigRational> coeffsLowHigh = lagrange(subset);
            List<BigInteger> intLowHigh = rationalToInts(coeffsLowHigh);
            if (intLowHigh != null && validate(intLowHigh, points)) {
                List<BigInteger> highLow = new ArrayList<>();
                for (int i = intLowHigh.size()-1; i>=0; i--) highLow.add(intLowHigh.get(i));
                while (highLow.size() < degree+1) highLow.add(0, BigInteger.ZERO);
                return highLow;
            }
        } while (nextCombination(idx, total, k));
        return null;
    }

    private static List<BigRational> lagrange(List<Point> pts){
        int k = pts.size();
        List<BigRational> c = new ArrayList<>();
        for (int i=0;i<k;i++) c.add(BigRational.of(0));
        for (int i=0;i<k;i++){
            BigInteger xi = pts.get(i).x;
            BigInteger yi = pts.get(i).y;
            List<BigRational> basis = new ArrayList<>();
            basis.add(BigRational.of(1));
            BigInteger denom = BigInteger.ONE;
            for (int j=0;j<k;j++){
                if (j==i) continue;
                BigInteger xj = pts.get(j).x;
                basis = mulLinear(basis, xj.negate());
                denom = denom.multiply(xi.subtract(xj));
            }
            BigRational scale = new BigRational(yi, denom);
            for (int d=0; d<basis.size(); d++){
                c.set(d, c.get(d).add(basis.get(d).multiply(scale)));
            }
        }
        return c;
    }

    private static List<BigRational> mulLinear(List<BigRational> poly, BigInteger a){
        int n = poly.size();
        List<BigRational> res = new ArrayList<>();
        for (int i=0;i<n+1;i++) res.add(BigRational.of(0));
        for (int i=0;i<n;i++){
            res.set(i+1, res.get(i+1).add(poly.get(i))); // *x
            res.set(i, res.get(i).add(poly.get(i).multiply(BigRational.of(a))));
        }
        return res;
    }

    private static List<BigInteger> rationalToInts(List<BigRational> coeffs){
        BigInteger lcm = BigInteger.ONE;
        for (BigRational r : coeffs) {
            BigInteger g = lcm.gcd(r.den);
            lcm = lcm.divide(g).multiply(r.den);
        }
        List<BigInteger> scaled = new ArrayList<>();
        for (BigRational r : coeffs){
            scaled.add(r.num.multiply(lcm.divide(r.den)));
        }
        if (!lcm.equals(BigInteger.ONE)) {
            for (BigInteger s : scaled) if (!s.mod(lcm).equals(BigInteger.ZERO)) return null;
            for (int i=0;i<scaled.size();i++) scaled.set(i, scaled.get(i).divide(lcm));
        }
        BigInteger gAll = BigInteger.ZERO;
        for (BigInteger s : scaled) gAll = gAll.equals(BigInteger.ZERO) ? s.abs() : gAll.gcd(s.abs());
        if (!gAll.equals(BigInteger.ZERO) && !gAll.equals(BigInteger.ONE))
            for (int i=0;i<scaled.size();i++) scaled.set(i, scaled.get(i).divide(gAll));
        return scaled;
    }

    private static boolean validate(List<BigInteger> lowHigh, List<Point> all){
        for (Point p : all) {
            if (!eval(lowHigh, p.x).equals(p.y)) return false;
        }
        return true;
    }

    private static BigInteger eval(List<BigInteger> lowHigh, BigInteger x){
        BigInteger r = BigInteger.ZERO;
        for (int i=lowHigh.size()-1;i>=0;i--){
            r = r.multiply(x).add(lowHigh.get(i));
        }
        return r;
    }

    private static boolean nextCombination(int[] idx, int n, int k){
        for (int i=k-1;i>=0;i--){
            if (idx[i] < n - k + i){
                idx[i]++;
                for (int j=i+1;j<k;j++)
                    idx[j] = idx[j-1] + 1;
                return true;
            }
        }
        return false;
    }

    private static BigInteger parseInBase(String s, int base){
        BigInteger res = BigInteger.ZERO;
        BigInteger b = BigInteger.valueOf(base);
        for (char c : s.toUpperCase().toCharArray()){
            int v;
            if (c>='0' && c<='9') v = c - '0';
            else v = 10 + (c - 'A');
            if (v >= base) throw new IllegalArgumentException("Digit " + c + " invalid for base " + base);
            res = res.multiply(b).add(BigInteger.valueOf(v));
        }
        return res;
    }

    private static String readAll(InputStream in) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (BufferedReader br = new BufferedReader(new InputStreamReader(in))) {
            String line;
            while ((line = br.readLine()) != null) sb.append(line).append('\n');
        }
        return sb.toString();
    }

    private static void printResult(int degree, List<BigInteger> coeffsHighLow, List<Point> points){
        System.out.println("Degree: " + degree);
        System.out.println("Coefficients (highest -> constant):");
        for (int i=0;i<coeffsHighLow.size();i++){
            int pow = degree - i;
            System.out.println("a" + pow + " = " + coeffsHighLow.get(i));
        }
        StringBuilder poly = new StringBuilder("P(x) = ");
        for (int i=0;i<coeffsHighLow.size();i++){
            if (i>0) poly.append(" + ");
            BigInteger c = coeffsHighLow.get(i);
            int pow = degree - i;
            poly.append(c);
            if (pow > 0){
                poly.append("*x");
                if (pow > 1) poly.append("^").append(pow);
            }
        }
        System.out.println(poly);

        List<BigInteger> lowHigh = new ArrayList<>();
        for (int i=coeffsHighLow.size()-1;i>=0;i--) lowHigh.add(coeffsHighLow.get(i));

        System.out.println("\nVerification:");
        for (Point p : points){
            BigInteger val = eval(lowHigh, p.x);
            System.out.println("P(" + p.x + ") = " + val + " (expected " + p.y + ") " +
                    (val.equals(p.y) ? "OK" : "MISMATCH"));
        }
    }
}