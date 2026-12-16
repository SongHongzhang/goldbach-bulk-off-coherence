import Mathlib

namespace BOC.HeightGoshawk
open Finset

theorem classify (s d a b : ℤ) (hs : 3*|d| < s) (hd : d ≠ 0)
    (ha : a = -s ∨ a = d ∨ a = d-s)
    (hb : b = -s ∨ b = d ∨ b = d-s)
    (hc : a+b = 0 ∨ a+b = -s ∨ a+b = d ∨ a+b = d-s) :
    (a = -s ∧ b = d) ∨ (a = d ∧ b = -s) := by
  have h1 := le_abs_self d
  have h2 := neg_le_abs d
  omega

theorem corners (x y n s d : ℤ) (he : x+y=n) :
    (x-s)+y=n-s ∧ x+(y+d)=n+d ∧ (x-s)+(y+d)=n-s+d := by omega

theorem square (a b c d : ℝ) :
    (1-(a+c))-(-1-(a+d))-(-1-(b+c))+(1-(b+d)) = 4 := by ring

theorem l1 (a b c d : ℝ) :
    4 ≤ |1-(a+c)|+|-1-(a+d)|+|-1-(b+c)|+|1-(b+d)| := by
  linarith [square a b c d, le_abs_self (1-(a+c)), neg_le_abs (-1-(a+d)),
    neg_le_abs (-1-(b+c)), le_abs_self (1-(b+d))]

theorem closedSum (m : ℕ) (x y : ℕ → ℕ) (a b : ℕ → ℤ)
    (h : x m = x 0) :
    (∑ i ∈ range m, ((a (x i)+b (y i))-(a (x (i+1))+b (y i)))) = 0 := by
  simp only [add_sub_add_right_eq_sub]
  rw [sum_range_sub' (fun i => a (x i)), h, sub_self]

theorem shiftRoot (n a b : ℤ) (ha : 3*|a| < n) (hb : 3*|b| < n) :
    -a ≠ n+b := by
  have h := neg_le_abs a
  have g := neg_le_abs b
  have z := abs_nonneg a
  omega

theorem forced (s : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) (hi : i ∈ s)
    (hf : ∑ j ∈ s, f j = 0) (h : f i ≠ 0) :
    ∃ j ∈ s, j ≠ i ∧ f j ≠ 0 := by
  by_contra! hn
  exact h ((sum_eq_single_of_mem i hi hn).symm.trans hf)

theorem unitCost (s : Finset ℕ) (w : ℕ → ℝ) (h : ∀ i ∈ s, |w i| ≤ 1) :
    |∑ i ∈ s, w i| ≤ s.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum h

#print axioms classify
#print axioms corners
#print axioms square
#print axioms l1
#print axioms closedSum
#print axioms shiftRoot
#print axioms forced
#print axioms unitCost

end BOC.HeightGoshawk
