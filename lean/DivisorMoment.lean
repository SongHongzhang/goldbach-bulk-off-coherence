import Mathlib

open Finset Real

namespace BOC.DivisorMoment

/-- One exponential controls both the tail and the transition region. -/
theorem cut (x s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    min 1 (exp (x/2)) ≤ exp (s*x) := by
  rcases le_total 0 x with hx | hx
  · exact min_le_of_left_le (one_le_exp (mul_nonneg hs hx))
  · exact min_le_of_right_le (exp_le_exp.mpr (by nlinarith))

/-- The odds at a prime p are 1/(p-1), its probability is 1/p. -/
theorem factor (p z : ℝ) (hp : 1 < p) :
    1 + 1/(p-1) * z = (1+1/(p-1)) * (1+(z-1)/p) := by
  have : 0 < p := by linarith
  field_simp
  ring

/-- A finite unnormalized estimate, including all subsets crossing the cutoff. -/
theorem bound {ι : Type*} (A : Finset ι) (p x : ι → ℝ) (B s : ℝ)
    (hp : ∀ i, 1 < p i) (hx : ∀ i, 0 ≤ x i) (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    (∑ D ∈ A.powerset, (∏ i ∈ D, 1 / (p i - 1)) *
      min 1 (exp (((∑ i ∈ D, x i) - B) / 2))) ≤
    (∏ i ∈ A, (1 + 1 / (p i - 1))) *
      exp ((∑ i ∈ A, (exp (s * x i) - 1) / p i) - s * B) := by
  have hw : ∀ i, 0 < 1 / (p i - 1) := fun i => one_div_pos.mpr (sub_pos.mpr (hp i))
  have hz : ∀ i, 0 ≤ (exp (s * x i) - 1) / p i := by
    intro i
    exact div_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg hs (hx i))))
      (zero_le_one.trans (hp i).le)
  calc
    _ ≤ (∏ i ∈ A, (1 + 1/(p i-1) * exp (s * x i))) * exp (-(s*B)) := by
      rw [prod_one_add, sum_mul]
      refine sum_le_sum fun D _ => ?_
      rw [prod_mul_distrib, mul_assoc, ← exp_sum, ← exp_add, ← mul_sum, ← sub_eq_add_neg,
        ← mul_sub]
      exact mul_le_mul_of_nonneg_left (cut _ _ hs hs') (prod_nonneg fun i _ => (hw i).le)
    _ = (∏ i ∈ A, (1 + 1 / (p i - 1))) *
        (∏ i ∈ A, (1 + (exp (s * x i) - 1) / p i)) * exp (-(s*B)) := by
      rw [← prod_mul_distrib]
      exact congrArg (· * exp (-(s*B))) (prod_congr rfl fun i _ => factor _ _ (hp i))
    _ ≤ _ := by
      rw [sub_eq_add_neg, exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (prod_one_add_le_exp_sum A hz)
        (prod_nonneg fun i _ => add_nonneg zero_le_one (hw i).le)) (exp_pos _).le

end BOC.DivisorMoment

#print axioms BOC.DivisorMoment.cut
#print axioms BOC.DivisorMoment.factor
#print axioms BOC.DivisorMoment.bound
