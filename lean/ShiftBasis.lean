import Mathlib

namespace BOC.ShiftBasis

theorem rankOne (a b z : ℝ) :
    (a + z*b)^2 ≤ (1+z^2)*(a^2+b^2) := by
  nlinarith [sq_nonneg (z*a-b)]

theorem survivor {a b m v s z : ℝ} (hs : 0 ≤ s)
    (hm : |m| ≤ s*z) (hv : v ≤ 1+s) :
    a^2+2*m*a*b+v*b^2 ≤ (1+s*z^2)*a^2+(1+2*s)*b^2 := by
  have ht : m*a*b ≤ s*z*|a| * |b| := by
    calc
      m*a*b ≤ |m*a*b| := le_abs_self _
      _ = |m| * |a| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ _ := by gcongr
  have hu := mul_nonneg hs (sq_nonneg (z*|a| - |b|))
  rw [sub_sq, mul_pow, sq_abs, sq_abs] at hu
  nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg b)]

theorem hit {p : ℝ} (hp : 2 < p) :
    (1+1/(p-2))*(1-1/p) = 1+1/(p*(p-2)) := by
  have h₁ : p ≠ 0 := by linarith
  have h₂ : p-2 ≠ 0 := by linarith
  field_simp
  ring

theorem collision (m : ℕ) (n : ℕ) (hn : n ≤ m) :
    m - n + 1 = m + 1 - n := by omega

theorem factor {k p : ℝ} (hk : 0 ≤ k) (hp : 4 ≤ p) :
    (1 + 8*k/p) / (p-2) ≤ 1 / p + (4 + 16*k)/p^2 := by
  have hp' : 0 < p := by linarith
  have hp'' : 0 < p-2 := by linarith
  field_simp
  nlinarith [mul_nonneg hk (show 0 ≤ p-4 by linarith)]

end BOC.ShiftBasis
#print axioms BOC.ShiftBasis.rankOne
#print axioms BOC.ShiftBasis.survivor
#print axioms BOC.ShiftBasis.hit
#print axioms BOC.ShiftBasis.collision
#print axioms BOC.ShiftBasis.factor
