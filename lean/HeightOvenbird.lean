import Mathlib

namespace BOC.HeightOvenbird

theorem baseline (w u r a : ℤ)
    (hb : a ≤ r+u) (hw : r+w+2*u-a ≤ 0) : w+u ≤ 0 := by omega

theorem four (r t u v j : ℤ) (hr : j ≤ r+2*t)
    (hv : v ≤ t+u) (hu : 0 ≤ u) :
    j+v ≤ r+3*(t+u) := by omega

theorem sizes (n l s a b m : ℤ)
    (ha : 2*a=5*n-2*l-s) (hb : 2*b=3*n-2*l+s)
    (hm : m=3*n-l) :
    2*a-m=2*n-l-s ∧ 2*b-m=s-l := by omega

theorem forced (w t u r base pos neg loss : ℝ)
    (hw : w=r+t+2*u-base) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hb : base ≤ r+u)
    (hp : base+loss ≤ pos+4*(u+2*t))
    (hr : pos+neg ≤ r+2*t) :
    loss+neg ≤ 11*w := by linarith

theorem threshold (b q n x : ℝ) (h : 0 < q) (hb : 0 ≤ b)
    (h1 : n*q/(b+q) ≤ x) : n*q ≤ x*(b+q) :=
  (div_le_iff₀ (by linarith : 0 < b+q)).mp h1

theorem rankScale (n e q b : ℝ) (hq : 0 < q) (hb : 0 ≤ b)
    (h : 0 ≤ n) (he : 0 ≤ e) (he' : e ≤ 1/2) :
    n*q/(4*(q+b)) ≤ (1-e^2)*n*((q/2)/(q+b)) := by
  field_simp
  nlinarith [mul_nonneg (mul_nonneg h hq.le) (show 0 ≤ 1/4-e^2 by nlinarith)]

#print axioms baseline
#print axioms four
#print axioms sizes
#print axioms forced
#print axioms threshold
#print axioms rankScale

end BOC.HeightOvenbird
