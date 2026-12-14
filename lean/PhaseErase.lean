import Mathlib

namespace BOC.PhaseErase
open Complex
open scoped ComplexConjugate

theorem erase (w : ℂ) (h : w.re ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + 2*b = 1 ∧
      (a : ℂ) + b*w + b*conj w = 0 := by
  have hp : 0 < 1 - w.re := by linarith
  refine ⟨-w.re / (1-w.re), 1 / (2*(1-w.re)), div_nonneg (by linarith) hp.le,
    by positivity, ?_, ?_⟩
  · field_simp
    ring
  · apply Complex.ext
    · simp only [add_re, ofReal_re, ofReal_im, mul_re, conj_re, conj_im, zero_re, zero_mul, sub_zero]
      field_simp
      ring
    · simp only [add_im, ofReal_re, ofReal_im, mul_im, conj_re, conj_im, zero_im, zero_mul, add_zero, zero_add]
      ring

theorem product_zero {ι : Type*} (I : Finset ι)
    (P : ι → ℂ → ℂ) (z : ι → ℂ) (h : ∀ i ∈ I, P i (z i) = 0)
    (j : ι) (hj : j ∈ I) :
    ∏ i ∈ I, P i (z j) = 0 :=
  Finset.prod_eq_zero hj (h j hj)

theorem mix {x y z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + 2*b = 1) :
    min x (min y z) ≤ a*x + b*y + b*z := by
  set m := min x (min y z)
  have hx : m ≤ x := min_le_left _ _
  have hy : m ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have hz : m ≤ z := (min_le_right _ _).trans (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_left hz hb, congrArg (fun t : ℝ => t*m) hab]

end BOC.PhaseErase
#print axioms BOC.PhaseErase.erase
#print axioms BOC.PhaseErase.product_zero
#print axioms BOC.PhaseErase.mix
