import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepGroups

theorem triangle (x y z : ℝ) (a : x+y=0) (b : y+z=0) (c : x+z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  constructor
  · linarith
  constructor <;> linarith

theorem pair (a b x y : ℝ) (h : x+y=0) :
    x*(a-b)+y*(b-a)=2*x*(a-b) := by rw [show y= -x by linarith]; ring

theorem cross (a b x y z : ℝ) (h : x+y=0) :
    x*(z-a)+y*(z-b)=x*(b-a) := by rw [show y= -x by linarith]; ring

theorem balance (u v x : ℝ) :
    -x*(v/2-u)=x*u-x/2*v := by ring

theorem cap (x y z : ℝ) (hx : x≤0) (h : z=x-y/2) (hz : 0≤z) :
    z≤(-y)/2 ∧ y≤0 := by constructor <;> linarith

theorem lower (c u v w p : ℝ) (a : c=4+2*u+2*v-2*w)
    (h : w≤p+u/2) : 4-2*p+u+2*v≤c := by linarith

theorem propagate (x y z : ℝ) (h : z=y-x/2) : x=2*y-2*z := by linarith

theorem chain (d u v : ℝ) (hd : 0<d) (h : 2≤2*d*(u+v)) :
    1/d≤u+v := by
  apply (div_le_iff₀ hd).mpr
  linarith

theorem prefixEnd (l r m : ℝ) (hl : 0<l) (hm : 0<m)
    (w : ℝ) (h : w=(1+(m+1-r)/l)/m) :
    1-(r-2)/l+w+(m-1)/l-(m+1)*w=0 := by
  rw [h]
  field_simp
  ring

theorem cost (l : ℝ) (k : ℝ)
    (u : k=4+2*(1+(1+1-2)/l)/1-2/l) : k=6-2/l := by
  rw [u]
  ring

#print axioms triangle
#print axioms pair
#print axioms cross
#print axioms balance
#print axioms cap
#print axioms lower
#print axioms propagate
#print axioms chain
#print axioms prefixEnd
#print axioms cost

end BOC.HeightStepGroups
