import Mathlib

namespace BOC.WideSpectrum
open Finset
open scoped ComplexConjugate

theorem gram {ι : Type*} (I : Finset ι) (a : ι → ℂ) (G : ι → ι → ℂ) {B : ℝ}
    (hs : ∀ i ∈ I, ∀ j ∈ I, ‖G i j‖ = ‖G j i‖)
    (hr : ∀ i ∈ I, ∑ j ∈ I, ‖G i j‖ ≤ B) :
    ‖∑ i ∈ I, ∑ j ∈ I, a i * conj (a j) * G i j‖ ≤
      B * ∑ i ∈ I, ‖a i‖^2 := by
  have row : ∑ i ∈ I, ∑ j ∈ I, ‖a i‖^2 * ‖G i j‖ ≤ B * ∑ i ∈ I, ‖a i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have col : ∑ i ∈ I, ∑ j ∈ I, ‖a j‖^2 * ‖G i j‖ ≤ B * ∑ i ∈ I, ‖a i‖^2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) row
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [hs i hi j hj]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (‖a i‖^2 * ‖G i j‖ + ‖a j‖^2 * ‖G i j‖) / 2 := by
      refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      nlinarith [mul_nonneg (sq_nonneg (‖a i‖ - ‖a j‖)) (norm_nonneg (G i j))]
    _ ≤ _ := by
      simp_rw [← sum_div, sum_add_distrib]
      linarith

theorem middle {u : ℝ} (hu : 1/100 ≤ u) :
    1/1000 + (5/2)*(65/100)*u - 2*u ≤ -11/4000 := by linarith

theorem high {u : ℝ} (hu : u ≤ 1/100) :
    2*((5/2)*(65/100)*u-u) - (1/10)/3 ≤ -1/48 := by linarith

theorem low {u : ℝ} :
    (5/2)*(2*(7/100)+1/10)*u-u = -(2/5)*u := by ring

end BOC.WideSpectrum

#print axioms BOC.WideSpectrum.gram
#print axioms BOC.WideSpectrum.middle
#print axioms BOC.WideSpectrum.high
#print axioms BOC.WideSpectrum.low
