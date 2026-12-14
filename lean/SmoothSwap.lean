import Mathlib

open Real
noncomputable section
namespace BOC.SmoothSwap

/-- Quantitative lower bound on t times the derivative of the principal price. -/
theorem derivative {t : ℝ} (ht : 4 ≤ t) :
    1/4 ≤ t * ((t-1)*((t-1)*(t-2)-2*log t)/(t*(t-2))^2) := by
  have h : 0 < t := by linarith
  have h' : 0 < t-2 := by linarith
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < t/2)
  rw [Real.log_div h.ne' (by norm_num)] at hl
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hk : 2 * log t ≤ t := by linarith
  have hpoly : 0 ≤ 3*(t-4)^3 + 20*(t-4)^2 + 36*(t-4) + 8 := by
    have := sub_nonneg.mpr ht
    positivity
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (sub_nonneg.mpr hk)]

theorem far {p : ℝ} (hp : 3 ≤ p) :
    4/9 ≤ 2*(1-1/p^2) - (p-1)^2/(p*(p-2)) := by
  have h : 0 < p := by linarith
  have h' : 0 < p-2 := by linarith
  have ha : 1/p^2 ≤ 1/9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb : (p-1)^2/(p*(p-2)) ≤ 4/3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Integrating a positive derivative on the price scale. -/
theorem stable {t D ε L V : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hmain : 1/4 ≤ t * V) (herr : |L-D*V| ≤ ε/t) (h : 4*ε ≤ D) :
    0 ≤ L := by
  have h₁ := (abs_le.mp herr).1
  rw [← neg_div, div_le_iff₀ ht] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hmain hD
  apply nonneg_of_mul_nonneg_left _ ht
  linarith

/-- Smoothing controls a short translated increment in proportion to its length. -/
theorem short {p z A B U V D E : ℝ}
    (hz : 0 ≤ z)
    (hU : U ≤ z*(D+E)) (hV : V ≤ z*(D+E))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hab : A+B = p-1)
    (hDE : 0 ≤ D+E) :
    A*U+B*V ≤ p*z*(D+E) := by
  have hx := add_le_add (mul_le_mul_of_nonneg_left hU hA)
    (mul_le_mul_of_nonneg_left hV hB)
  rw [← add_mul, hab] at hx
  linarith [mul_nonneg hz hDE]

end BOC.SmoothSwap

#print axioms BOC.SmoothSwap.derivative
#print axioms BOC.SmoothSwap.far
#print axioms BOC.SmoothSwap.stable
#print axioms BOC.SmoothSwap.short
