import Mathlib

namespace BOC.Primorial

theorem traceRule (a b d : ℝ) :
    (a^2-a*d+2*b^2)^2 + (b*(a+d))^2 =
      ((a-d)^2+4*b^2)*(a^2+b^2) := by ring

theorem mixed (a b d : ℝ) :
    (a^2-a*d+2*b^2)*(b*(a+d)) +
      (d^2-a*d+2*b^2)*(b*(a+d)) =
      ((a-d)^2+4*b^2)*(b*(a+d)) := by ring

theorem direction (a b x y z : ℝ) :
    (-2*a*x+a*z-4*b*y)*(a^2+4*b^2)
      + (a^2+2*b^2)*(a*(x-z)+4*b*y) =
    -a*(a^2+6*b^2)*x - 8*b^3*y + 2*a*b^2*z := by ring

theorem gap {a b : ℝ} (hb : 0 < b) :
    |a| < Real.sqrt (a^2+4*b^2) := by
  apply (Real.lt_sqrt (abs_nonneg _)).mpr
  rw [sq_abs]
  nlinarith

theorem interpolate {a b m c d x : ℝ}
    (ha : d ≤ a) (hb : b ≤ -d) (hd : 0 < d)
    (hm : |m| ≤ 1) (h1 : m*a+c = a) (h2 : m*b+c = -b) :
    d * |(|x| - (m*x+c))| ≤ 2 * |x-a| * |x-b| := by
  rw [abs_le] at hm
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, show x-(m*x+c) = (1-m)*(x-a) by linarith,
        abs_mul, abs_of_nonneg (show 0 ≤ 1-m by linarith)]
    calc
      _ = (d*(1-m))*|x-a| := by ring
      _ ≤ (2*|x-b|)*|x-a| := mul_le_mul_of_nonneg_right (by
        rw [abs_of_nonneg (show 0 ≤ x-b by linarith)]
        nlinarith [mul_nonneg hd.le (show 0 ≤ 1+m by linarith)]) (abs_nonneg _)
      _ = _ := by ring
  · rw [abs_of_nonpos hx, show -x-(m*x+c) = (-1-m)*(x-b) by linarith,
        abs_mul, abs_of_nonpos (show -1-m ≤ 0 by linarith), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      rw [abs_of_nonpos (show x-a ≤ 0 by linarith)]
      nlinarith [mul_nonneg hd.le (show 0 ≤ 1-m by linarith)]) (abs_nonneg _)

theorem low {s t d e b : ℝ} (hb : 0 < b) (hs : 0 ≤ s)
    (h : b * s ≤ t*d + e) : s^2 ≤ ((t*d+e)/b)^2 :=
  pow_le_pow_left₀ hs ((le_div_iff₀ hb).2 (by rwa [mul_comm])) 2

end BOC.Primorial
#print axioms BOC.Primorial.traceRule
#print axioms BOC.Primorial.mixed
#print axioms BOC.Primorial.direction
#print axioms BOC.Primorial.gap
#print axioms BOC.Primorial.interpolate
#print axioms BOC.Primorial.low
