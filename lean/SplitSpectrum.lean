import Mathlib

namespace BOC.SplitSpectrum
open Finset

theorem negative (x : ℝ) :
    |max (-x) 0 - max (-(x-x^3)) 0| ≤ 2*x^2 * |1-x| := by
  by_cases hx : x ≤ 0
  · have h : 0 ≤ 1-x := by linarith
    rw [abs_of_nonneg h, max_eq_left (by linarith : 0 ≤ -x)]
    rcases le_total 0 (-(x-x^3)) with hy | hy
    · rw [max_eq_left hy, abs_le]
      constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx]
    · rw [max_eq_right hy, sub_zero, abs_of_nonneg (by linarith : 0 ≤ -x)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx]
  have h0 : 0 ≤ x := (not_le.mp hx).le
  rw [max_eq_right (by linarith : -x ≤ 0), zero_sub, abs_neg,
    abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  rcases le_total x 1 with h | h
  · refine le_trans ?_ (by positivity : 0 ≤ 2*x^2 * |1-x|)
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h),
      mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (by linarith : 1-x ≤ 0)]
    nlinarith [mul_nonneg h0 (sq_nonneg (x-1))]

theorem split (x : ℝ) : max x 0 = x + max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -x)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0), add_zero]

theorem budget {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {a : ℝ} (ha : 0 < a) :
    |∑ i ∈ s, w i * (max (-x i) 0 - max (-(x i-x i^3)) 0)| ≤
      a * (∑ i ∈ s, w i * x i^2) + a⁻¹ * (∑ i ∈ s, w i * (x i^2 * (1-x i)^2)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  refine (mul_le_mul_of_nonneg_left (negative _) (hw i hi)).trans ?_
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add, ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul]
  have h := mul_nonneg (mul_nonneg (hw i hi) (sq_nonneg (x i))) (sq_nonneg (a-|1-x i|))
  rw [sub_sq, sq_abs] at h
  nlinarith only [h]

theorem increment {b u r t : ℝ} (hb : 0 ≤ b)
    (h : u ≤ b * Real.exp (r*t)) (hs : r*t ≤ 1) :
    u ≤ b * Real.exp 1 := by
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) hb)

end BOC.SplitSpectrum
#print axioms BOC.SplitSpectrum.negative
#print axioms BOC.SplitSpectrum.split
#print axioms BOC.SplitSpectrum.budget
#print axioms BOC.SplitSpectrum.increment
