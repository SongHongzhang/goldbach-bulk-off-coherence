import Mathlib

namespace BOC.HeightSpadebill

theorem jump (x y : ℤ) :
    |x|+|y-x|+|y|=2*max (max |x| |y|) |x-y| := by
  simp only [abs_eq_max_neg]
  omega

theorem gain (x y : ℤ) :
    |x|+|y|-max (max |x| |y|) |x-y| =
    if 0 ≤ x*y then min |x| |y| else 0 := by
  simp only [abs_eq_max_neg]
  split
  · rename_i h
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · omega
    · by_cases hz : x=0 ∨ y=0
      · omega
      · have h1 : 0 < x := by omega
        have h2 : y < 0 := by omega
        exact False.elim ((not_lt_of_ge h) (mul_neg_of_pos_of_neg h1 h2))
    · by_cases hz : x=0 ∨ y=0
      · omega
      · have h1 : x < 0 := by omega
        have h2 : 0 < y := by omega
        exact False.elim ((not_lt_of_ge h) (mul_neg_of_neg_of_pos h1 h2))
    · omega
  · rename_i h
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · exact False.elim (h (mul_nonneg hx hy))
    · omega
    · omega
    · exact False.elim (h (mul_nonneg_of_nonpos_of_nonpos hx hy))

theorem counts (a b : ℤ) :
    a+(-2*a+b)+(a-2*b)+b=0 ∧ a+(-2*a+b)=b-a ∧ a+(-2*a+b)+(a-2*b) = -b := by
  omega

theorem mass (x y : ℤ) :
    x+y=(max x 0+max y 0)-(max (-x) 0+max (-y) 0) := by omega

theorem single (d : ℤ) :
    max (max |d| |0|) |d-0|=|d| := by simp [abs_nonneg]

theorem contraction (x y : ℤ) (h : x ≤ y) : |y-x|=y-x := abs_of_nonneg (sub_nonneg.mpr h)

theorem matching (a b : ℕ) :
    (a-min a b:ℕ)+(b-min a b:ℕ)=a-b+(b-a) := by omega

#print axioms jump
#print axioms gain
#print axioms counts
#print axioms mass
#print axioms single
#print axioms contraction
#print axioms matching

end BOC.HeightSpadebill
