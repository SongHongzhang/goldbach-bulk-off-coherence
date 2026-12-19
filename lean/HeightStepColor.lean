import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepColor

private def runBlock (a b : ℤ) (p : ℤ × ℤ × ℤ) :=
  let (x,y,z) := p
  (x+a*y+(1-a)*z,-b*x+y+(1-b)*z,z)

private def rightMap (a : ℤ) (x y z : ℤ) := (x-a*y,y+z,z)
private def leftMap (b : ℤ) (p : ℤ × ℤ × ℤ) :=
  let (x,y,z) := p
  (x-z,y+b*x-2*z,z)

theorem reduceBlock (a b x y z : ℤ) :
    leftMap b (runBlock a b (rightMap a x y z)) = (x,(1+a*b)*y,z) := by
  simp only [leftMap, rightMap, runBlock, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

private def u0 (x y : ℤ) := (x+y,y)
private def u1 (x y : ℤ) := (x+y,x)
private def v0 (x y : ℤ) := (y,x-y)
private def v1 (x y : ℤ) := (x-y,y)

theorem crossA (x y : ℤ) : u0 (v1 x y).1 (v1 x y).2 = (x,y) := by
  simp [u0, v1]

theorem crossB (x y : ℤ) : u1 (v0 x y).1 (v0 x y).2 = (x,y) := by
  simp [u1, v0]

theorem directA (x y : ℤ) : u0 (2*(v0 x y).1) (v0 x y).2 = (x+y,x-y) := by
  change (2*y+(x-y),x-y) = _
  rw [show 2*y+(x-y)=x+y by ring]

theorem directB (x y : ℤ) : u1 (v1 x y).1 (2*(v1 x y).2) = (x+y,x-y) := by
  change (x-y+2*y,x-y) = _
  rw [show x-y+2*y=x+y by ring]

theorem four (a b c d : ℤ) :
    4*a = (a+b+c+d)+(a+b-c-d)+(a-b+c-d)+(a-b-c+d) := by ring

theorem extra (q t l z h e : ℝ)
    (hs : h ≤ 3*z) (he : 4*(q+3*z)+8*t-140*h ≤ e) :
    (4*(q+2*t+l)+8*z-e)/4 ≤ l+104*z := by linarith

theorem folded (m a b c d x y z w : ℤ) :
    m*(a+b+c+d)-(x+y+z+w)=(m*a-x)+(m*b-y)+(m*c-z)+(m*d-w) := by ring

theorem repair (a b : ℤ) : (2+(1-a*b))-a*b=1+2*(1-a*b) := by ring

#print axioms reduceBlock
#print axioms crossA
#print axioms crossB
#print axioms directA
#print axioms directB
#print axioms four
#print axioms extra
#print axioms folded
#print axioms repair

end BOC.HeightStepColor
