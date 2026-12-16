import Mathlib

namespace BOC.HeightRook

open Finset

theorem noWrap (p x y : ℤ) (h : p ∣ x-y) (a : 7*|x| ≤ 6*p)
    (b : 7*|y| < p) : x = y := by
  by_contra hn
  have hp : p ≤ |x-y| := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn))
    (by rcases le_total 0 (x-y) with ht|ht
        · rwa [abs_of_nonneg ht]
        · rw [abs_of_nonpos ht]
          exact dvd_neg.mpr h)
  linarith [abs_sub x y]

theorem sameStep (u v a k : ℚ) : u+a+k = v+a ↔ u+k = v := by
  constructor <;> intro h <;> linarith

theorem opposite (t a : ℚ) : -t-a = -(t+a) := by ring

theorem pathSum (s : Finset ℤ) (h : ∀ i ∈ s, |i| ≤ 10) :
    s ⊆ Icc (-10) 10 := by
  intro i hi
  exact mem_Icc.mpr (abs_le.mp (h i hi))

theorem rootBudget {ι : Type*} (s : Finset ι) (d : ι → ℕ) (D n : ℕ)
    (hd : ∀ i ∈ s, D ≤ d i) (hn : ∑ i ∈ s, d i ≤ n) :
    s.card * D ≤ n := by
  calc
    s.card * D = ∑ _i ∈ s, D := by simp
    _ ≤ _ := sum_le_sum hd
    _ ≤ _ := hn

theorem orderBudget (D : ℕ) : ∑ j ∈ range D, (j+1) ≤ D*D := by
  calc
    _ ≤ ∑ _j ∈ range D, D := sum_le_sum fun i hi => mem_range.mp hi
    _ = D*D := by simp

theorem classPair (a b : ℝ) :
    (a-b)/4 + (a-b)/4 = (a-b)/2 := by ring

theorem classLoss : ((-1:ℝ)-(2+(-1))/2)/2 = -3/4 := by norm_num

theorem density (x b C : ℝ) (hc : 0 < C)
    (h : -(x/2)-C*b ≤ -(2/3)*x) : x/(6*C) ≤ b := by
  apply (div_le_iff₀ (by positivity : 0 < 6*C)).mpr
  linarith

#print axioms noWrap
#print axioms sameStep
#print axioms opposite
#print axioms pathSum
#print axioms rootBudget
#print axioms orderBudget
#print axioms classPair
#print axioms classLoss
#print axioms density

end BOC.HeightRook
