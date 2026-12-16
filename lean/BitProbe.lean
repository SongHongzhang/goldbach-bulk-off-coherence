import Mathlib

namespace BOC.BitProbe

theorem oneSide (z : ℝ) :
    2*z^2 - z^4 - 2*z ≤ 4 * (if z < 0 then (1:ℝ) else 0) := by
  split_ifs with h
  · have k : 0 ≤ (-z) * (-z-1)^2 * (-z+2) := by
      have hz : 0 < -z := by linarith
      positivity
    linarith [sq_nonneg (z+2)]
  · have hz : 0 ≤ z := le_of_not_gt h
    have k : 0 ≤ z * (z-1)^2 * (z+2) := by positivity
    linarith [sq_nonneg z]

theorem fraction {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (a : ∑ i ∈ s, z i = 0) (b : 15 * (∑ i ∈ s, (z i)^2) = s.card)
    (c : ∑ i ∈ s, (z i)^4 ≤ ∑ i ∈ s, (z i)^2) :
    (s.card : ℝ) ≤ 60 * (∑ i ∈ s, if z i < 0 then (1:ℝ) else 0) := by
  have h := Finset.sum_le_sum (s := s) (fun i _ => oneSide (z i))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, a, mul_zero, sub_zero] at h
  linarith

theorem fourth {a b c d : ℝ} (h : a = 3*b^2 - 2*c + 24*d)
    (k : 8*d ≤ (2*b)^2) (hc : 0 ≤ c) : a ≤ 15*b^2 := by
  linarith

theorem cyclic {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i)^2 ≤
    (∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g

theorem contrast {x y : ℤ} (h : x = -1 ∨ x = 0 ∨ x = 1)
    (k : y = -1 ∨ y = 0 ∨ y = 1) :
    2 * (padicNorm 2 (x+y : ℤ) - padicNorm 2 (x-y : ℤ)) = (x:ℚ)*y := by
  have two : padicValRat 2 2 = 1 := by
    simpa using padicValRat.self (p := 2) (by decide)
  rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl <;>
    norm_num [padicNorm.neg, padicNorm.padicNorm_p_of_prime, two]

theorem digitProduct {ι : Type*} (s : Finset ι) (x y c : ι → ℚ) :
    (∑ i ∈ s, c i*x i) * (∑ j ∈ s, c j*y j) =
    ∑ i ∈ s, ∑ j ∈ s, (c i*c j)*(x i*y j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

#print axioms oneSide
#print axioms fraction
#print axioms fourth
#print axioms cyclic
#print axioms contrast
#print axioms digitProduct
end BOC.BitProbe
