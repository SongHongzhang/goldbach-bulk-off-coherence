import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightAlias

theorem cosPair (u : ℝ) :
    -(9:ℝ)/8 ≤ u+(2*u^2-1) := by nlinarith [sq_nonneg (4*u+1)]

theorem amplify (x y : ℝ) (h : y=2*x) (hx : 0≤x) :
    x≤y ∧ 4*x=2*y := by constructor <;> linarith

theorem gap (l m r : ℝ) (hl : 0<l) (hm : 0<m)
    (h : l ≤ 2*m*r) : 1/(2*m) ≤ r/l := by
  field_simp
  linarith

theorem twoSided (x u : ℝ) (hu : u≤1/4) (a : -3/4≤x) (b : x≤1-u) :
    -(1-u)≤x ∧ x≤1-u := by constructor <;> linarith

theorem sieveCost (a b e r : ℝ) (h : a≤e) (g : b≤3*r) :
    a+b≤e+3*r := by linarith

theorem edgeCost (x y z : ℝ) (h : 0≤x) (g : y≤z) : x*y≤x*z :=
  mul_le_mul_of_nonneg_left g h

theorem diagonal (b a e d : ℝ) (h : b-a≤e) (g : a-d≤e) :
    b-d≤2*e := by linarith

theorem ratioChange (x y d e : ℝ) (hd : 0<d) (he : 0<e) :
    x/d-y/e=(x-y)/d+y/e*((e-d)/d) := by
  field_simp
  ring

theorem separate (x y u v s : ℝ) (hu : u-x≤s) (hv : y-v≤s)
    (h : 2*s+1≤u-v) : 1≤x-y := by linarith

#print axioms cosPair
#print axioms amplify
#print axioms gap
#print axioms twoSided
#print axioms sieveCost
#print axioms edgeCost
#print axioms diagonal
#print axioms ratioChange
#print axioms separate

end BOC.HeightAlias
