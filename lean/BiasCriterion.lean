import Mathlib

open Finset Real

namespace BOC.BiasCriterion

/-- Replace a sharp boundary and its tail by one logarithmic moment. -/
theorem logMoment {x B : ℝ} (hx : 0 ≤ x) (hB : 0 < B) :
    B * min 1 (exp ((x - B) / 2)) ≤ x + 2 := by
  rcases le_total B x with h | h
  · exact (mul_le_of_le_one_right hB.le (min_le_left ..)).trans (by linarith)
  have he : exp ((x-B)/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [min_eq_right he]
  have hu := mul_le_mul_of_nonneg_right (add_one_le_exp ((B-x)/2)) (exp_pos ((x-B)/2)).le
  rw [← exp_add, show (B-x)/2 + (x-B)/2 = 0 by ring, exp_zero] at hu
  nlinarith [exp_pos ((x-B)/2), mul_le_mul_of_nonneg_left he hx]

/-- Bound only the omitted shifts by the second moment on the full family. -/
theorem omitShifts {ι : Type*} (s t : Finset ι) (f : ι → ℝ) (h : t ⊆ s) :
    (∑ i ∈ t, |f i|)^2 ≤ (t.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := t) (f := fun i => |f i|)
  simp only [sq_abs] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg (f i))) (by positivity))

/-- With a bound on the negative correction, split according to the size of W.
The constants e and m represent the total error and the desired margin. -/
theorem criterion {J Δ K S W a A T e m : ℝ}
    (ha : 0 ≤ a) (hs : S ≤ W) (hw : W ≤ A)
    (hk : -(a * S) ≤ K) (hj : Δ + K - e ≤ J)
    (hsmall : W ≤ T → -e ≤ Δ) (hlarge : T < W → a * A + e ≤ Δ)
    (hcost : a * T + 2 * e + m ≤ 1/1152) (hm : m ≤ 1/1152) :
    -(1/1152) + m ≤ J := by
  rcases le_or_gt W T with h | h
  · linarith [hsmall h, mul_le_mul_of_nonneg_left (hs.trans h) ha]
  · linarith [hlarge h, mul_le_mul_of_nonneg_left (hs.trans hw) ha]

/-- The gap between the two second-order cutoff constants pays both errors. -/
theorem margin {c c' t : ℝ} (hc : c < c') (ht : c' < t) :
    (t-c')/(1152*(t-c)) + (c'-c)/(1152*(t-c)) = 1/1152 := by
  have hp : 0 < t-c := by linarith
  field_simp
  ring

end BOC.BiasCriterion

#print axioms BOC.BiasCriterion.logMoment
#print axioms BOC.BiasCriterion.omitShifts
#print axioms BOC.BiasCriterion.criterion
#print axioms BOC.BiasCriterion.margin
