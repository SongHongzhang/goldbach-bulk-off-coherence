import Mathlib

namespace BOC.LinearPhase

theorem sixth {x y r b : ℝ} (hx : 1/2 ≤ x) (hr : x ≤ r)
    (he : r^2 = x^2 + y^2) (hy : |y| ≤ b) :
    r - x ≤ b^2 := by
  have h : y^2 ≤ b^2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+x-1 by linarith)]

theorem loss {a r e : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (he : 0 ≤ e) (h : a - e ≤ r) : a^2 - r^2 ≤ 2*a*e := by
  rcases le_total a r with h' | h'
  · nlinarith [mul_nonneg ha he]
  · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ a+r by linarith),
      mul_le_mul_of_nonneg_right h' he]

theorem exclude {w t : ℝ} (hw : 0 < w) (hc : Real.cos (w*t) < 0) :
    Real.pi / 2 / w < |t| := by
  rw [div_lt_iff₀ hw, mul_comm, ← abs_of_pos hw, ← abs_mul]
  by_contra! h
  exact hc.not_ge (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2)

end BOC.LinearPhase
#print axioms BOC.LinearPhase.sixth
#print axioms BOC.LinearPhase.loss
#print axioms BOC.LinearPhase.exclude
