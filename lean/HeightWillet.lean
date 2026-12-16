import Mathlib

namespace BOC.HeightWillet
open Finset

theorem part (x y c : ℝ) :
    |max (x-c) 0-max (y-c) 0| ≤ |x-y| := by
  apply abs_le.mpr
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]

theorem weight (x y c w : ℝ) (hw : 0 ≤ w) (hv : w ≤ 2) :
    w*(max (x-c) 0-max (y-c) 0) ≤ 2*|x-y| := by
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (part x y c)) hw).trans
    (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

theorem mask (x c t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) :
    t*(x-c) ≤ max (x-c) 0 := by
  by_cases h : x ≤ c
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr h)) (le_max_right _ _)
  exact le_trans (mul_le_of_le_one_left (sub_nonneg.mpr (le_of_not_ge h)) hu) (le_max_left _ _)

theorem optimalMask (x c : ℝ) :
    (if c < x then (1:ℝ) else 0)*(x-c) = max (x-c) 0 := by
  split_ifs with h
  · rw [one_mul,max_eq_left (sub_nonneg.mpr h.le)]
  rw [zero_mul,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem penalty (s : Finset ℕ) (x y c w : ℕ → ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 2) :
    ∑ i ∈ s, w i * (max (x i-c i) 0-max (y i-c i) 0) ≤
      2 * ∑ i ∈ s, |x i-y i| := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => weight _ _ _ _ (h i hi).1 (h i hi).2

theorem budget (x y z b : ℝ) (h : x+2*y ≤ 4*b) (g : z ≤ y) :
    z ≤ 2*b-x/2 := by linarith

#print axioms part
#print axioms weight
#print axioms mask
#print axioms optimalMask
#print axioms penalty
#print axioms budget

end BOC.HeightWillet
