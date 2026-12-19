import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightGreyPipit

theorem dominates (p a b : ℝ) (ha : 0 ≤ a) (hb : p ≤ b) :
    p ≤ p+a*(b-p) := le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr hb))

theorem primeSide (p b : ℝ) : p+1*(b-p)=b := by ring

theorem complement (x y a b : ℝ) (h : x*a=x) :
    (1-x)*(y+a*(b-y))=y+a*b-a*y-x*b := by
  linear_combination (y-b)*h

theorem localGeneric (p : ℝ) (hp : 2 < p) :
    (1-2/p)*(p/(p-1))^2=1-(1/(p-1))^2 := by
  have : 0 < p-1 := by linarith
  have : 0 < p := by linarith
  field_simp
  ring

theorem localShared (p : ℝ) (hp : 2 < p) :
    (1-1/p)*(p/(p-1))^2=p/(p-1) := by
  have : 0 < p-1 := by linarith
  have : 0 < p := by linarith
  field_simp

theorem mainCost (l s t : ℝ) :
    l+(l+16*s-4*s)+(l+16*t-4*t-4*t)=3*l+12*s+8*t := by ring

theorem overlap (x y z : ℝ) :
    x*y+x*z=(x*(y+z)) := by ring

#print axioms dominates
#print axioms primeSide
#print axioms complement
#print axioms localGeneric
#print axioms localShared
#print axioms mainCost
#print axioms overlap

end BOC.HeightGreyPipit
