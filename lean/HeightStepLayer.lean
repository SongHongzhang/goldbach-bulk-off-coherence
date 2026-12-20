import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepLayer

def same (u v p q : ℤ) := p*q+(u-p)*(v-q)

theorem mixed (u v w z p q : ℤ) :
    same u w p q - same u z p q - same v w p q + same v z p q = (u-v)*(w-z) := by
  unfold same
  ring

theorem weight (u v w z : ℝ) :
    (1+u*w)-(1+u*z)-(1+v*w)+(1+v*z)=(u-v)*(w-z) := by ring

theorem signed (u v w z a b c d p : ℝ) :
    (a*c-u*w*p)-(a*d-u*z*p)-(b*c-v*w*p)+(b*d-v*z*p) =
      (a-b)*(c-d)-(u-v)*(w-z)*p := by ring

theorem integerRow (F D u v : ℤ) :
    (F*D*(u-v))^2=(F*D)^2*(u-v)^2 := by ring

theorem linearPart (D z : ℝ) (hd : 0 < D) :
    ((D^2-z)/D)^2 - D^2 = -2*z+z^2/D^2 := by
  field_simp
  ring

theorem patch (a b c d : ℝ) :
    (a-b-c+d)^2 - (a^2-b^2-c^2+d^2) = 2*((b+c-a-d)*(b+c)+a*d-b*c) := by ring

theorem norm (j w x y z p q r s : ℝ) :
    (1+w*y)*(p-j)-(1+w*x)*(q-j)-(1+z*y)*(r-j)+(1+z*x)*(s-j) =
      ((1+w*y)*p-(1+w*x)*q-(1+z*y)*r+(1+z*x)*s)-(w-z)*(y-x)*j := by ring

theorem budget (j x y e : ℝ) (h : x-j=y+e) (hx : -1/2304 ≤ x)
    (hy : y ≤ 1/4608) (he : e ≤ 1/4608) : -1/1152 ≤ j := by linarith

#print axioms mixed
#print axioms weight
#print axioms signed
#print axioms integerRow
#print axioms linearPart
#print axioms patch
#print axioms norm
#print axioms budget

end BOC.HeightStepLayer
