import Mathlib

namespace BOC.HeightDacnis

theorem split (c l b : ℤ) (hl : 0 < l) (hb : 0 < b) :
    ∃ j r s : ℤ, c = l*b*j+l*r+s ∧ 0 ≤ r ∧ r < b ∧ 0 ≤ s ∧ s < l := by
  refine ⟨(c/l)/b,(c/l)%b,c%l,?_, Int.emod_nonneg _ hb.ne',
    Int.emod_lt_of_pos _ hb, Int.emod_nonneg _ hl.ne', Int.emod_lt_of_pos _ hl⟩
  have e := Int.emod_add_mul_ediv c l
  have f := Int.emod_add_mul_ediv (c/l) b
  linear_combination -e - l*f

theorem selector (u l b c j r s a : ℤ) (h : c=l*b*j+l*r+s) :
    l*(u+r)-c+(a-(l*u-l*b*j)+s) = a := by rw [h]; ring

theorem digitBounds (l b r s : ℤ) (hl : 0 < l) (hr : 0 ≤ r) (hb : r < b)
    (hs : 0 ≤ s) (ht : s < l) : 0 ≤ l*r+s ∧ l*r+s < l*b := by
  constructor
  · exact add_nonneg (mul_nonneg hl.le hr) hs
  · nlinarith [mul_le_mul_of_nonneg_left (show r+1 ≤ b by omega) hl.le]

theorem deficit (a x y t : ℝ) (ha : 0 ≤ a) (h : 0 ≤ x-y) (g : x-y ≤ t) :
    a*y ≤ a*x ∧ a*x ≤ a*y+a*t := by constructor <;> nlinarith

theorem productCost (l b w : ℝ) (hl : l ≠ 0) (hb : b ≠ 0) :
    b*l*(w/(l*b)+2) = w+2*l*b := by field_simp

theorem opposite (y t e : ℝ) (he : 0 < e) (h : |y-(t+2*e)| ≤ e) :
    t < y := by linarith [(abs_le.mp h).1]

#print axioms split
#print axioms selector
#print axioms digitBounds
#print axioms deficit
#print axioms productCost
#print axioms opposite

end BOC.HeightDacnis
