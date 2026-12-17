import Mathlib

namespace BOC.HeightGoldeneye

theorem cancel (a b c x y : ℝ) :
    (a+b*x+c*x^2)-(a+b*y+c*y^2) = b*(x-y)+c*(x^2-y^2) := by ring

theorem smooth (t x e : ℝ) (he : 0 ≤ e) (ht : |t-x| ≤ e) :
    |max 0 t - max 0 x| ≤ e := by grind

theorem errorPair (a b u v e : ℝ) (h : |a-u| ≤ e) (g : |b-v| ≤ e) :
    |(a-b)-(u-v)| ≤ 2*e := by grind

theorem scale (b r : ℝ) (h : 0 < b) (k : 0 < r) :
    b/r+b^3/(r^3*(b/r)^2) = 2*b/r := by
  field_simp
  ring

theorem halfMean (x t : ℝ) (ht : 0 ≤ t) :
    max 0 (-(t*x)) = t*max 0 (-x) := by
  rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_neg]

#print axioms cancel
#print axioms smooth
#print axioms errorPair
#print axioms scale
#print axioms halfMean

end BOC.HeightGoldeneye
