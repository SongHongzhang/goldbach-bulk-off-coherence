import Mathlib

namespace BOC.HeightFloridaJay

theorem centered (a b w q y : ℤ) (hb : 0 ≤ b) (hq : 0 < q)
    (hw : |w| * 2 ≤ q) (hy : |y| * 2 ≤ q) (e : y = b*w+a*q) :
    |a| * 2 ≤ b+1 := by
  apply le_of_mul_le_mul_right _ hq
  have t : |a*q| ≤ |y| + |b*w| := by
    rw [show a*q = y-b*w by linarith]
    exact abs_sub _ _
  rw [abs_mul, abs_of_pos hq, abs_mul, abs_of_nonneg hb] at t
  nlinarith [mul_le_mul_of_nonneg_left hw hb]

theorem primitive (b u v q s : ℤ) (h : u*v + q*s = 1)
    (w : q ∣ b*u) : q ∣ b := by
  have k := dvd_add (dvd_mul_of_dvd_left w v) (dvd_mul_of_dvd_right
    (dvd_mul_right q s) b)
  convert k using 1
  linear_combination -b*h

theorem inverseCriterion (u v q s t b : ℤ) (h : u*v+q*s=1) :
    q ∣ b*u-t ↔ q ∣ b-t*v := by
  constructor
  · intro w
    convert dvd_add (dvd_mul_of_dvd_left w v) (dvd_mul_of_dvd_right
      (dvd_mul_right q s) b) using 1
    linear_combination -b*h
  · intro w
    convert dvd_sub (dvd_mul_of_dvd_left w u) (dvd_mul_of_dvd_right
      (dvd_mul_right q s) t) using 1
    linear_combination t*h

theorem height (g x y q : ℤ) (h : g ∣ x) (k : g ∣ q) (b a : ℤ)
    (e : y = b*x+a*q) (hne : y ≠ 0) : g ≤ |y| := by
  have d : g ∣ y := by
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h b) (dvd_mul_of_dvd_right k a)
  apply Int.le_of_dvd (abs_pos.mpr hne)
  rcases le_total 0 y with t|t
  · rwa [abs_of_nonneg t]
  · rw [abs_of_nonpos t]
    exact dvd_neg.mpr d

theorem joint (c g a x : ℕ) :
    Nat.gcd (c*a) (c*g*x) = c * Nat.gcd a (g*x) := by
  rw [mul_assoc, Nat.gcd_mul_left]

theorem preserve (x k d g : ℕ) :
    Nat.gcd (g*d) (g*(x+k*d)) = g * Nat.gcd d x := by
  rw [Nat.gcd_mul_left, Nat.gcd_add_mul_right_right]

theorem scale (H c q e : ℝ) (hH : 0 < H) (hc : 0 < c) :
    c/H*q ≤ e ↔ q ≤ H/c*e := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc, div_le_iff₀ hH]
  constructor <;> intro h <;> linarith

#print axioms centered
#print axioms primitive
#print axioms inverseCriterion
#print axioms height
#print axioms joint
#print axioms preserve
#print axioms scale

end BOC.HeightFloridaJay
