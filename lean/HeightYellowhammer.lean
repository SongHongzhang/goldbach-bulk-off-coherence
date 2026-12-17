import Mathlib

namespace BOC.HeightYellowhammer

theorem smallPrime (a b : ℝ) (ha : a ≤ 513/1000) (hb : b ≤ 17/10000) :
    33/20*a+9/5*b-17/20 ≤ -49/100000 ∧ 15/8*(a+b)-1 < -3/100 := by
  constructor <;> linarith

theorem unique (b c : ℝ) (hb : 3/2000 < b) (hc : 3/2000 < c) :
    17/10000 < b+c := by linarith

theorem separate (x y z w : ℝ) :
    (x+y)*(z+w)-x*z=y*z+x*w+y*w := by ring

theorem decay (a b : ℝ) (ha : 513/1000 ≤ a) (hb : 3/2000 ≤ b) :
    3/4000 + 39/2000000 ≤ a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem boundary (u v t a b : ℝ) (ht : 0 < t) :
    t*((a+u/t)*(b+v/t)-a*b)=b*u+a*v+u*v/t := by field_simp; ring

theorem scale (b H L s : ℝ) (hb : 0 < b) :
    (b/2)*(4/(3*b)*H+2/b*L+s)=2/3*H+L+b*s/2 := by field_simp; ring

theorem constant (b : ℝ) (hb : 0 < b) (hu : b < 1) :
    2/(b^2*(1-b))/(4/(3*b))^2=9/(8*(1-b)) := by
  have h : 0 < 1-b := by linarith
  field_simp
  ring

theorem weighted (h a b c : ℝ) : h*(a+b+c)-h*a=h*b+h*c := by ring

#print axioms smallPrime
#print axioms unique
#print axioms separate
#print axioms decay
#print axioms boundary
#print axioms scale
#print axioms constant
#print axioms weighted

end BOC.HeightYellowhammer
