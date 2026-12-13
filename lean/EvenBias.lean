import Mathlib

open Finset

namespace BOC.EvenBias

variable {ι : Type*} [Fintype ι]

/-- A row-sum bound for allowed partners of the same sign. -/
theorem rows (A : ι → ι → ℝ) (w v : ι → ℝ) (J M : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = J)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≤ M) :
    ∑ i, ∑ j, A i j * w i * v j ≤ J * M * ∑ i, w i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ j, A i j * w i * M :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (mul_nonneg (hA i j) (hw i))
    _ = _ := by rw [← sum_mul, ← sum_mul, hr]; ring

/-- Only the opposite-sign edges can be oriented with the positive label. -/
theorem opposite (A : ι → ι → ℝ) (w χ : ι → ℝ) (J M : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = J)
    (hs : ∀ i j, A i j = A j i)
    (ho : ∀ i j, A i j ≠ 0 → χ i = -χ j)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ M) (hc : ∀ i, -1 ≤ χ i) :
    ∑ i, ∑ j, A i j * w i * w j ≤ J * M * ∑ i, (1 + χ i) * w i := by
  have hz : (∑ i, ∑ j, A i j * (χ i * w i) * w j) = 0 := by
    have h : (∑ i, ∑ j, A i j * (χ i * w i) * w j) =
        -(∑ i, ∑ j, A i j * (χ i * w i) * w j) := by
      conv_rhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases he : A i j = 0
      · rw [← hs i j, he]; ring
      rw [← hs i j, ho i j he]
      ring
    linarith
  have h := rows A (fun i => (1 + χ i) * w i) w J M hA hr
    (fun i => mul_nonneg (by linarith [hc i]) (hw i)) hu
  simp only [add_mul, one_mul, mul_add, sum_add_distrib, hz, add_zero] at h ⊢
  exact h

/-- Recover a lower bound for positive-label mass, with losses at failed sums. -/
theorem extract {k a B F b : ℝ} (hk : 1 ≤ k)
    (hf : 0 ≤ F) (h : k * a * (1 - F) ≤ (k - 1) + (k + 1) * B)
    (ha : a ≤ 1) (hb : (k + 1) * b ≤ k * a - (k - 1)) :
    b - F ≤ B := by
  have h₁ : k * a ≤ k + 1 := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < k+1 by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h₁ hf]

def budget (k t b ε : ℝ) : Prop :=
  (k+1) * b ≤ k * (905/1000) * (1 - 1/t) - (k-1) ∧
  1/(6*t) + ε / (1/(3*t) + ε) + 1/2500 < 7/10 * b

theorem constants :
    budget 3 8 (9/100) (1/1000) ∧
    budget 5 16 (1/25) (1/5000) ∧
    budget 9 128 (1/125) (1/100000) := by
  norm_num [budget]

end BOC.EvenBias

#print axioms BOC.EvenBias.rows
#print axioms BOC.EvenBias.opposite
#print axioms BOC.EvenBias.extract
#print axioms BOC.EvenBias.constants
