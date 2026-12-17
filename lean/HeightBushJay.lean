import Mathlib

namespace BOC.HeightBushJay

theorem oddPair (a : ℂ) (b c j : ℕ) :
    (b:ℂ)*a^(2*j+1)+(c:ℂ)*(-a)^(2*j+1) =
      ((b:ℂ)-c)*a*(a^2)^j := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
  ring

theorem discriminant (p n q s : ℕ) (h : p ∣ q) (k : p^n ∣ s) :
    p^(n+1) ∣ q*s := by
  rw [pow_succ, mul_comm q]
  exact mul_dvd_mul k h

theorem gain (r t u z : ℝ) (hr : 0 < r) (h : 4*r ≤ z)
    (ht : r*Real.log z ≤ r*Real.log (2*r)+2*r*r*t*u) :
    Real.log 2 ≤ 2*r*t*u := by
  have g := Real.log_le_log (by positivity : 0 < 2*(2*r)) (by linarith : 2*(2*r) ≤ z)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)] at g
  apply le_of_mul_le_mul_left _ hr
  nlinarith [mul_le_mul_of_nonneg_left g hr.le]

theorem isolate (r s z : ℂ) (hr : r ≠ s) :
    (z-r)/(s-r) * (s-r) = z-r := by
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hr))

theorem block (a b L M : ℝ) (h : a ≤ b*L) (k : b ≤ M)
    (hL : 0 ≤ L) : a ≤ M*L := h.trans (mul_le_mul_of_nonneg_right k hL)

theorem scaled (X D : ℝ) (hx : 0 < X) (hd : 0 < D) :
    (X/D)*(X/D^2)*X/X^2=X/D^3 := by
  field_simp

theorem period (f : ℤ → ℤ) (m : ℤ) (hf : ∀ y, f (y+m)=f y) :
    f (3+m)-f 1=f 3-f 1 := by rw [hf]

#print axioms oddPair
#print axioms discriminant
#print axioms gain
#print axioms isolate
#print axioms block
#print axioms scaled
#print axioms period

end BOC.HeightBushJay
