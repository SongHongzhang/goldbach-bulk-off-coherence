import Mathlib

namespace BOC.HeightPardalote

theorem linear (x y : ℤ) :
    x+x+(-x)+(-x)=0 ∧ y+(-y)+y+(-y)=0 := by constructor <;> ring

theorem marginal (x y : ℤ) :
    x*y+x*(-y)+(-x)*y+(-x)*(-y)=0 := by ring

theorem triple (x y : ℤ) :
    x*y*(-1)+x*(-y)*1+(-x)*y*1+(-x)*(-y)*(-1) = -4*(x*y) := by ring

theorem addRows (n l s : ℤ) (h : s ≤ n) :
    |4*(n-s)|-4*(n-l)=4*(l-s) := by
  rw [abs_of_nonneg (by omega : 0 ≤ 4*(n-s))]
  ring

theorem hinge (l s : ℤ) :
    max (4*(l-s)) 0 = 4*max (l-s) 0 := by omega

theorem degrees (n l : ℤ) (ha : -n ≤ l) (hb : l ≤ n) :
    8*n ≤ 12*n-4*l ∧ 12*n-4*l ≤ 16*n := by omega

theorem budget (c a m v b h e : ℝ) (hh : 0 ≤ h)
    (he : 2*(b-v) ≤ e) (hc : c=2*h*v) (hb : 2*h*b=a-m) :
    a-m-h*e ≤ c := by nlinarith [mul_le_mul_of_nonneg_left he hh]

#print axioms linear
#print axioms marginal
#print axioms triple
#print axioms addRows
#print axioms hinge
#print axioms degrees
#print axioms budget

end BOC.HeightPardalote
