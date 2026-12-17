import Mathlib

namespace BOC.HeightAzureTit

theorem row (a : ℤ) (ha : a = -1 ∨ a = 1) (j : ℤ) (hj : j = 0 ∨ j = 1) :
    min (2+2*j) (2-a+2*(1-j)) = 2-a*j := by
  rcases ha with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

theorem signedMean (g : ℝ) : Real.sign g * |g| = g := by
  rcases lt_trichotomy g 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

theorem variance (p s : ℝ) (hs : s^2 = 1) :
    p*(s-p*s)^2 + (1-p)*(0-p*s)^2 = p*(1-p) := by
  linear_combination (p-p^2)*hs

theorem shared (p u v : ℝ) :
    1+p*((1+u)*(1+v)-1) - (1+p*u)*(1+p*v) = p*(1-p)*u*v := by ring

theorem tilt (q r m : ℝ) (h : m ≠ 0) :
    (q+r)/m*q - m*((q+r)/m)^2/2 = (q^2-r^2)/(2*m) := by field_simp; ring

theorem entropyPair (x y t : ℝ) (ht : 0 ≤ t) (h : y ≤ x) :
    (Real.exp (t*x)-Real.exp (t*y))*(t*x-t*y) ≤
      Real.exp (t*x)*t^2*(x-y)^2 := by
  have e := Real.add_one_le_exp (t*y-t*x)
  rw [Real.exp_sub] at e
  have r := (le_div_iff₀ (Real.exp_pos (t*x))).mp e
  have u := mul_le_mul_of_nonneg_right r (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h ht))
  linarith only [u]

theorem normalize (b x n t l g : ℝ) (hx : x ≠ 0) (hl : l ≠ 0) (ht : t ≠ 0) :
    b*x/(n*t)*(t*g/(x*l)) = b*g/(n*l) := by
  by_cases hn : n = 0
  · simp [hn]
  field_simp

#print axioms row
#print axioms signedMean
#print axioms variance
#print axioms shared
#print axioms tilt
#print axioms entropyPair
#print axioms normalize

end BOC.HeightAzureTit
