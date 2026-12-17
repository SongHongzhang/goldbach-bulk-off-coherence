import Mathlib

namespace BOC.HeightLongtail

theorem meanDiff (b r s y k u : ℝ) :
    (b+r)+(b-s)+(k+u)+(-(k+u)) -
    ((b+y)+(b-y)+(k-u)+(-(k-u))) = r-s := by ring

theorem varianceDiff (b r s y k u : ℝ) :
    (b+r)^2+(b-s)^2+(k+u)^2+(-(k+u))^2 -
    ((b+y)^2+(b-y)^2+(k-u)^2+(-(k-u))^2) =
    2*b*(r-s)+(r^2+s^2-2*y^2)+8*k*u := by ring

theorem budget (k n t d h : ℝ) :
    8*k*(k*n*t/(4*d*h^2))=2*k^2*n*t/(d*h^2) := by ring

theorem centered (s t m : ℝ) :
    (s-m^2)-(t-m^2)=s-t := by ring

theorem varianceToSd (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*s*max 0 (s-t) = max 0 (s^2-t^2)+(max 0 (s-t))^2 := by
  rcases le_total s t with h | h
  · rw [max_eq_left (by linarith : s-t ≤ 0), max_eq_left (by nlinarith : s^2-t^2 ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ s-t), max_eq_right (by nlinarith : 0 ≤ s^2-t^2)]
    ring

theorem closing (j e c : ℝ) (a : max 0 (-j-1/2304) ≤ c+e)
    (b : c ≤ 1/4608) (h : e ≤ 1/4608) :
    -(1:ℝ)/1152 ≤ j := by linarith [le_max_right (0:ℝ) (-j-1/2304)]

#print axioms meanDiff
#print axioms varianceDiff
#print axioms budget
#print axioms centered
#print axioms varianceToSd
#print axioms closing

end BOC.HeightLongtail
