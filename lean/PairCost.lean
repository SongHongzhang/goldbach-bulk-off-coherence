import Mathlib

namespace BOC.PairCost

open Finset

variable {ι : Type*} (s : Finset ι) (z d : ι → ℝ)

theorem variance (b : ℝ) (h : ∑ i ∈ s, z i = (s.card : ℝ) * b) :
    (∑ i ∈ s, (z i - b)^2) = (∑ i ∈ s, z i ^ 2) - s.card * b^2 := by
  have e : (∑ i ∈ s, (z i - b)^2) =
      (∑ i ∈ s, z i ^ 2) - 2*b * (∑ i ∈ s, z i) + s.card * b^2 := by
    rw [← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, h]
  ring

theorem completion (b t : ℝ) (h : ∑ i ∈ s, d i = 0) :
    (∑ i ∈ s, (d i + t * (z i - b))^2) =
    (∑ i ∈ s, d i ^ 2) + 2*t * (∑ i ∈ s, d i * z i) +
        t^2 * (∑ i ∈ s, (z i-b)^2) := by
  have e : (∑ i ∈ s, (d i + t * (z i - b))^2) =
      (∑ i ∈ s, d i ^ 2) + 2*t * (∑ i ∈ s, d i * z i) +
        t^2 * (∑ i ∈ s, (z i-b)^2) - 2*t*b * (∑ i ∈ s, d i) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simpa only [h, mul_zero, sub_zero] using e

theorem optimal (b : ℝ) (h : ∑ i ∈ s, d i = 0) :
    (∑ i ∈ s, d i * z i)^2 ≤
    (∑ i ∈ s, d i ^ 2) * (∑ i ∈ s, (z i-b)^2) := by
  have e : (∑ i ∈ s, d i * (z i-b)) = ∑ i ∈ s, d i * z i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h, zero_mul, sub_zero]
  rw [← e]
  exact sum_mul_sq_le_sq_mul_sq s d (fun i => z i-b)

theorem attain (b t : ℝ) (h : ∑ i ∈ s, z i = (s.card : ℝ) * b) :
    let u := fun i => -t * (z i-b)
    (∑ i ∈ s, u i) = 0 ∧
    (∑ i ∈ s, u i * z i) = -t * (∑ i ∈ s, (z i-b)^2) ∧
    (∑ i ∈ s, u i ^ 2) = t^2 * (∑ i ∈ s, (z i-b)^2) := by
  dsimp only
  have e : ∑ i ∈ s, (z i-b) = 0 := by
    rw [sum_sub_distrib, h, sum_const, nsmul_eq_mul, sub_self]
  refine ⟨by rw [← mul_sum, e, mul_zero], ?_, ?_⟩
  · calc
      _ = -t * (∑ i ∈ s, (z i-b)^2) - t*b * (∑ i ∈ s, (z i-b)) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [e, mul_zero, sub_zero]
  · rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem exchange (h : ∑ i ∈ s, d i ^ 2 = ∑ i ∈ s, z i ^ 2) :
    2 * ((∑ i ∈ s, z i ^ 2) - ∑ i ∈ s, d i * z i) =
      ∑ i ∈ s, (d i - z i)^2 := by
  calc
    _ = (∑ i ∈ s, d i ^ 2) + (∑ i ∈ s, z i ^ 2) -
        2 * (∑ i ∈ s, d i * z i) := by rw [h]; ring
    _ = _ := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring

end BOC.PairCost
#print axioms BOC.PairCost.variance
#print axioms BOC.PairCost.completion
#print axioms BOC.PairCost.optimal
#print axioms BOC.PairCost.attain
#print axioms BOC.PairCost.exchange
