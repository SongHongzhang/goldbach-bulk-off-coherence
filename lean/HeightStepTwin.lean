import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepTwin

theorem kernel (a b x y z u v w : ℤ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (h1 : ((3-b)*x+a*y+(1-a)*z-a*v)%2=0)
    (h2 : (b*x+y+(1-b)*z-v)%2=0)
    (h3 : ((a-b)*y+z)%2=0)
    (h4 : ((3-a)*u+b*v+(1-b)*w)%2=0)
    (h5 : (a*u+v+(1-a)*w)%2=0)
    (h6 : (w-z)%2=0) :
    x%2=0 ∧ y%2=0 ∧ z%2=0 ∧ u%2=0 ∧ v%2=0 ∧ w%2=0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num at * <;> omega

theorem cost (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    (1-b)^2+(1-a)^2+(a-b)^2=2*(1-a*b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem shear (a : ℤ) (ha : a=0 ∨ a=1) : 16+1+(a^2+1)=18+a := by
  rcases ha with rfl | rfl <;> decide

theorem constant (a b x y z : ℤ) :
    (1-b)*x+(1-a)*y+(a-b)*z=(x+y)+a*(z-y)-b*(x+z) := by ring

theorem loop (a : ℤ) (ha : a=0 ∨ a=1) :
    2+(1-a)-a*a=1+2*(1-a) := by
  rcases ha with rfl | rfl <;> decide

theorem parity (s t u : ℤ) (hs : s%2=1) (ht : t%2=1) (hu : u%2=1) :
    s ≠ t+u := by omega

theorem aggregate (m d n r t f : ℤ) :
    (4*d+8*m*(d-2*n))-(4*(d-3*n)+8*t+f+8*m*(d-2*n-r))
      =8*(m*r-t)+12*n-f := by ring

theorem bound (z p a : ℤ) (hz : 0 ≤ z) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hb : a ≤ p) :
    8*(2*p+z) ≤ 18*p+a+8*z ∧ 18*p+a+8*z ≤ 10*(2*p+z) := by omega

#print axioms kernel
#print axioms cost
#print axioms shear
#print axioms constant
#print axioms loop
#print axioms parity
#print axioms aggregate
#print axioms bound

end BOC.HeightStepTwin
