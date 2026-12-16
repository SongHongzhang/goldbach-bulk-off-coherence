import Mathlib

namespace BOC.HeightShell

open Finset

theorem separate {G : Type*} [Group G] (x y c : G) :
    x⁻¹*y=c ↔ y=x*c := by exact inv_mul_eq_iff_eq_mul

theorem symm {G : Type*} [Group G] (a : G → ℤ) (x y : G) :
    a (x⁻¹*y)+a ((x⁻¹*y)⁻¹) = a (y⁻¹*x)+a ((y⁻¹*x)⁻¹) := by
  simp [add_comm]

theorem diagonal {G : Type*} [Group G] [Fintype G] (a : G → ℤ) :
    ∑ x : G, (a (x⁻¹*x)+a ((x⁻¹*x)⁻¹)) = Fintype.card G * (2*a 1) := by
  simp [two_mul]

theorem rows {G : Type*} [Group G] [Fintype G] (a : G → ℝ) (x : G) :
    ∑ y, |a (x⁻¹*y)| = ∑ y, |a y| :=
  Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun y => |a y|)

theorem localError (x : ℝ) (hx : |x| ≤ 1/2) :
    0 ≤ x-Real.log (1+x) ∧ x-Real.log (1+x) ≤ 2*x^2 := by
  have h : 0 < 1+x := by linarith [neg_le_abs x]
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at l
  have c : (1+x)⁻¹ ≤ 1-x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith [neg_le_abs x])]
  constructor
  · linarith [Real.log_le_sub_one_of_pos h]
  · linarith

theorem sign {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (h : ∀ i, |v i| ≤ 1/2)
    (a : 0 ≤ ∑ i, Real.log (1+v i)) : 0 ≤ ∑ i, v i := by
  apply a.trans
  exact sum_le_sum fun i _ => sub_nonneg.mp (localError (v i) (h i)).1

theorem loss {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (h : ∀ i, |v i| ≤ 1/2) :
    (∑ i, v i) - (∑ i, Real.log (1+v i)) ≤ 2*∑ i, (v i)^2 := by
  rw [← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun i _ => (localError (v i) (h i)).2

theorem param (h t : ℝ) (hh : 0 < h) (ht : 0 < t) :
    h*t^4/(h*t^6)=1/t^2 ∧ (h*t^3)^2/(h^2*t^7)=1/t := by
  constructor <;> field_simp

#print axioms separate
#print axioms symm
#print axioms diagonal
#print axioms rows
#print axioms localError
#print axioms sign
#print axioms loss
#print axioms param

end BOC.HeightShell
