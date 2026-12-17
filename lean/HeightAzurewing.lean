import Mathlib

namespace BOC.HeightAzurewing

open Finset

theorem affineCount (S : Finset ℤ) (a b : ℤ) (ha : a ≠ 0) (T : ℕ)
    (h : ∀ i ∈ S, |a*i+b| ≤ (T:ℤ)) :
    S.card ≤ 2*T+1 := by
  have hu : S.card ≤ (Icc (-(T:ℤ)) T).card := by
    apply card_le_card_of_injOn (fun i => a*i+b)
    · exact fun i hi => mem_Icc.mpr (abs_le.mp (h i hi))
    · intro i _ j _ hij
      exact mul_left_cancel₀ ha (add_right_cancel hij)
  rw [Int.card_Icc] at hu
  omega

theorem grid (N P Q y : ℕ) (hp : 0 < P) (_hq : 0 < Q)
    (hy : 1 ≤ y) (h : y ≤ N) (hN : N ≤ P*Q) :
    ∃ j < Q, j*P < y ∧ y ≤ (j+1)*P := by
  refine ⟨(y-1)/P, (Nat.div_lt_iff_lt_mul hp).mpr ?_, ?_, ?_⟩
  · rw [mul_comm]
    omega
  · have := Nat.div_mul_le_self (y-1) P
    omega
  · have hh := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((y-1)/P))
    rw [Nat.succ_eq_add_one] at hh
    omega

theorem nonzero (x p k : ℤ) (hx : x ≠ 0) :
    x-k*p ≠ 0 ∨ p ≠ 0 := by
  by_cases h : p=0
  · left
    simpa [h] using hx
  · exact Or.inr h

theorem classes (X g J H : ℝ) (hg : 0 < g) (hj : 0 < J) (hh : 0 < H) :
    3*J*(X/(J*g^2*H^2)) = 3*X/H^2/g^2 := by field_simp

theorem cost (X J : ℝ) (hx : 0 < X) (hj : 0 < J) :
    Real.log (X/J)+Real.log J=Real.log X := by
  rw [Real.log_div hx.ne' hj.ne', sub_add_cancel]

theorem transition (H h K u : ℝ) (hh : 0 < h) :
    H-(H-u*H/h)+K*(H-u*H/h)/h=(u+K)*H/h-K*u*H/h^2 := by
  field_simp
  ring

#print axioms affineCount
#print axioms grid
#print axioms nonzero
#print axioms classes
#print axioms cost
#print axioms transition

end BOC.HeightAzurewing
