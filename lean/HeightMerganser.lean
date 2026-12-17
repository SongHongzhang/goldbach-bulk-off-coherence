import Mathlib

namespace BOC.HeightMerganser

theorem primeSign (x y u t : ℝ) :
    (1-x*u)*y*t=y*t-x*y*(u*t) := by ring

theorem remove (a l b s : ℝ) :
    a*l - (s*l - s*b) = s*b+(a-s)*l := by ring

theorem restore (s a d t r : ℝ) :
    s-a+d-(r-s*t)=s*(1+t)-a+d-r := by ring

theorem shiftBound (u v x : ℝ) (hx : |x| ≤ 1) :
    |u*x-v*x| ≤ |u-v| := by
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

theorem oddLocal (p : ℝ) (hp : 2 < p) :
    (1-1/(p-1)^2)*(-1/(p-2)) = -p/(p-1)^2 := by
  have h : 0 < p-2 := by linarith
  have k : 0 < p-1 := by linarith
  field_simp
  ring

#print axioms primeSign
#print axioms remove
#print axioms restore
#print axioms shiftBound
#print axioms oddLocal

end BOC.HeightMerganser
