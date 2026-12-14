import Mathlib

namespace BOC.StripGate

open Complex

theorem denom {w : ℂ} (hw : 0 ≤ w.re) :
    1 + normSq w ≤ normSq (1+w) := by
  simp only [normSq_apply, add_re, add_im, one_re, one_im]
  nlinarith

theorem half {w : ℂ} (hw : 0 ≤ w.re) (hs : 1 ≤ normSq w) :
    1/2 ≤ (w/(1+w)).re := by
  have h : 0 < normSq (1+w) := by linarith [denom hw]
  rw [div_re, ← add_div, le_div_iff₀ h]
  simp only [normSq_apply, add_re, add_im, one_re, one_im] at hs ⊢
  nlinarith

theorem right {w : ℂ} (hw : 0 ≤ w.re) :
    0 ≤ (w/(1+w)).re := by
  rw [div_re, ← add_div]
  apply div_nonneg _ (normSq_nonneg _)
  simp only [add_re, add_im, one_re, one_im]
  nlinarith [sq_nonneg w.im]

theorem decay {w : ℂ} (hw : 0 ≤ w.re) :
    ‖w/(1+w)^2‖ ≤ ‖w‖ ∧ ‖w/(1+w)^2‖ ≤ ‖w‖⁻¹ := by
  rw [norm_div, norm_pow, ← normSq_eq_norm_sq]
  have h := denom hw
  have hn := normSq_nonneg w
  have hp : 0 < normSq (1+w) := by linarith
  constructor
  · rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg w), norm_nonneg w]
  by_cases e : w = 0
  · simp [e]
  rw [← one_div, div_le_div_iff₀ hp (norm_pos_iff.mpr e), ← sq, ← normSq_eq_norm_sq]
  linarith

theorem distance {D C x : ℝ} (hd : 0 < D) (hc : 0 < C)
    (h : D * Real.exp (-x) ≤ C) : Real.log D - Real.log C ≤ x := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)] at h
  rw [← Real.log_div hd.ne' hc.ne', Real.log_le_iff_le_exp (by positivity),
    div_le_iff₀ hc, mul_comm]
  exact h

theorem width {a x b h d B C : ℝ} (hh : 0 < h) (hb : 0 < B) (hc : 0 < C)
    (hl : B*h*Real.exp (-(x-a)) ≤ C)
    (hr : Real.exp (d*h)*Real.exp (-(b-x)) ≤ C) :
    d*h + Real.log h + Real.log B - 2*Real.log C ≤ b-a := by
  have hx := distance (mul_pos hb hh) hc hl
  have hy := distance (Real.exp_pos _) hc hr
  rw [Real.log_mul hb.ne' hh.ne'] at hx
  rw [Real.log_exp] at hy
  linarith

theorem assemble {z w : ℂ} {e : ℝ} (hz : ‖z-1‖ ≤ e) (hw : ‖w-1‖ ≤ e)
    (he : e ≤ 1) : ‖z*w-1‖ ≤ 3*e := by
  have hn := (norm_nonneg _).trans hw
  have h : ‖w‖ ≤ 2 := by
    have h₁ := norm_sub_norm_le w 1
    rw [norm_one] at h₁
    linarith
  rw [show z*w-1=(z-1)*w+(w-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  linarith [mul_le_mul hz h (norm_nonneg w) hn]

end BOC.StripGate
#print axioms BOC.StripGate.denom
#print axioms BOC.StripGate.half
#print axioms BOC.StripGate.right
#print axioms BOC.StripGate.decay
#print axioms BOC.StripGate.distance
#print axioms BOC.StripGate.width
#print axioms BOC.StripGate.assemble
