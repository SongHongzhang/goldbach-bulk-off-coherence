import Mathlib

namespace BOC.HeightRockfowl

theorem dual (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*b/a=b ∧ a*b/b=a := by constructor <;> field_simp

theorem critical (z a : ℝ) :
    (z-a*(a+1))^2-z = (z-a^2)*(z-(a+1)^2) := by ring

theorem slope (z t : ℝ) (hz : 0 < z) (ht : z ≠ t) :
    1-t/z-1/(z-t) = ((z-t)^2-z)/(z*(z-t)) := by field_simp

theorem constants (a : ℝ) (ha : 1 ≤ a) :
    0 < 1/2-(2*a+1)/(4*a*(a+1)) := by
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem compareMin (a l : ℝ) (ha : 1 ≤ a) (hl : 2 ≤ (2*a+1)*l) :
    0 < (2*a*(a+1)+1)*l-(2*a+1) := by
  have h : 0 < l := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*a+1 by linarith)]

theorem pairCost (a m n : ℝ) : n*a*(a+1)+(2*a+1)*(m-n/2)+|m-n/2|
    = (n-m)*a^2+m*(a+1)^2-min m (n-m) := by
  rcases le_total m (n-m) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith : m-n/2 ≤ 0)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ m-n/2)]
    ring

theorem combine (a n diff r q l : ℝ) (hd : diff ≤ r)
    (hp : 0 ≤ (a+1)-(a*(a+1)+1/2)*l)
    (h : r*((a+1)-(a*(a+1)+1/2)*l) ≤
         q-n*a*(a+1)-(a*(a+1)+1/2)*diff*l) :
    n*a*(a+1)+(a+1)*diff ≤ q := by
  nlinarith [mul_le_mul_of_nonneg_right hd hp]

theorem minGap (x y : ℝ) : (|x-y|+|y|)/2 - |x/2-y| =
    (|x-y|+|y|-|x-2*y|)/2 := by
  rw [show x-2*y=2*(x/2-y) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

#print axioms dual
#print axioms critical
#print axioms slope
#print axioms constants
#print axioms compareMin
#print axioms pairCost
#print axioms combine
#print axioms minGap

end BOC.HeightRockfowl
