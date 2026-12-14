import Mathlib

open Finset Real

namespace BOC.PrimeTail

/-- If every selected column is hit and every selected row is hit at most once,
the row sum dominates the column sum. The weights are logarithms of primes. -/
theorem matchMass {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (a : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (ha : ∀ i ∈ S, ∀ j ∈ T, 0 ≤ a i j)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hy : ∀ j ∈ T, 0 ≤ y j)
    (hxy : ∀ i ∈ S, ∀ j ∈ T, y j ≤ x i)
    (hr : ∀ i ∈ S, ∑ j ∈ T, a i j ≤ 1)
    (hc : ∀ j ∈ T, 1 ≤ ∑ i ∈ S, a i j) :
    ∑ j ∈ T, y j ≤ ∑ i ∈ S, x i := by
  calc
    _ ≤ ∑ j ∈ T, ∑ i ∈ S, a i j * y j := by
      refine sum_le_sum fun j hj => ?_
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right (hc j hj) (hy j hj)
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, a i j * x i := by
      rw [sum_comm]
      exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hxy i hi j hj) (ha i hi j hj)
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right (hr i hi) (hx i hi)

/-- With independent cell hits, the sum of pair probabilities in a row
is at most the square of the total length assigned to the row. -/
theorem pairBudget {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, ∑ j ∈ s, (1 - exp (-a i)) * (1 - exp (-a j)) ≤
      (∑ i ∈ s, a i)^2 := by
  rw [sq, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hn : 0 ≤ 1 - exp (-a j) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (ha j hj)))
  exact mul_le_mul (by linarith [add_one_le_exp (-a i)])
    (by linarith [add_one_le_exp (-a j)]) hn (ha i hi)

/-- Undo exponential tilting on a one-sided interval.
The moment assumption is unnormalized. -/
theorem tilt {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (r μ R Z : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : 0 ≤ r) (hR : 0 < R)
    (hz : ∑ i ∈ s, w i * exp (r * X i) = Z)
    (hv : ∑ i ∈ s, w i * exp (r * X i) * (X i - μ)^2 ≤ R^2 * Z/2) :
    Z / 2 ≤ exp (r * (μ + R)) * ∑ i ∈ s with μ - R < X i, w i := by
  have h : R^2 * (∑ i ∈ s, w i * exp (r * X i)) ≤
      (∑ i ∈ s, w i * exp (r * X i) * (X i - μ)^2) +
       R^2 * (exp (r * (μ + R)) * ∑ i ∈ s with μ - R < X i, w i) := by
    rw [sum_filter, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hu := hw i hi
    have hp : 0 ≤ w i * exp (r * X i) := mul_nonneg hu (exp_pos _).le
    by_cases hs : (X i - μ)^2 < R^2
    · have hl : μ - R < X i := by
        by_contra! hle
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) hR.le]
      have ht : X i ≤ μ + R := by
        by_contra! hgt
        nlinarith [mul_nonneg (sub_nonneg.mpr hgt.le) hR.le]
      simp only [hl, ↓reduceIte]
      refine le_add_of_nonneg_of_le (mul_nonneg hp (sq_nonneg _)) ?_
      rw [mul_comm _ (w i)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hr)) hu) (sq_nonneg R)
    · refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
      rw [mul_comm (R^2)]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hs) hp
  rw [hz] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
  linarith

end BOC.PrimeTail

#print axioms BOC.PrimeTail.matchMass
#print axioms BOC.PrimeTail.pairBudget
#print axioms BOC.PrimeTail.tilt
