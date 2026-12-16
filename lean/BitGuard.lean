import Mathlib

namespace BOC.BitGuard

theorem multiplier {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    (s * (1-p/s) + (p-s)) / p = 0 ∧
    (s * (1-p/s)^2 + (p-s)) / p = (p-s)/s := by
  constructor <;> field_simp <;> ring

theorem combine {ι : Type*} (d : Finset ι) (a : ι → ℝ)
    (h : ∀ x ∈ d, 0 < a x) :
    ∑ x ∈ d, (a x)^2 * (a x)⁻¹ = ∑ x ∈ d, a x := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [sq, mul_assoc, mul_inv_cancel₀ (h x hx).ne',mul_one]

theorem mass {ι : Type*} (d : Finset ι) (a f : ι → ℝ)
    (h : ∀ x ∈ d, f x = 1) :
    ∑ x ∈ d, a x * f x = ∑ x ∈ d, a x := by
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx, mul_one]

theorem orthogonal {ι : Type*} (s : Finset ι) (M : ι → ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |M i j| ≤ t) (ht : 0 ≤ t) :
    |(∑ i ∈ s, ∑ j ∈ s, M i j) - ∑ i ∈ s, M i i| ≤ s.card^2*t := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [sq, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_erase_eq_sub hi]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ s.erase i, t := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact h i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset i s))) ht

theorem dual {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : x^2 ≤ c * x * y) : x ≤ c*y := by
  by_cases hz : x = 0
  · rw [hz]; exact mul_nonneg hc hy
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hx (Ne.symm hz))
  nlinarith

theorem gain {T h H C : ℝ} (ht : 0 < T) (hh : 0 < h) (hH : 0 < H) (s : ℕ) :
    (C*h/H)^(s+2)*(T/h)^s = (C*h/H)^2*(C*T/H)^s := by
  rw [pow_add, mul_comm _ ((C*h/H)^2), mul_assoc, ← mul_pow]
  congr 2
  field_simp

#print axioms multiplier
#print axioms combine
#print axioms mass
#print axioms orthogonal
#print axioms dual
#print axioms gain
end BOC.BitGuard
