import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightMirrorSign

theorem fejer (x : ℝ) :
    1+2*(4/5*x+3/5*(2*x^2-1)+2/5*(4*x^3-3*x)+1/5*(8*x^4-8*x^2+1)) =
    (4*x^2+2*x-1)^2/5 := by ring

theorem fejerLower (x : ℝ) :
    -(1/2) ≤ 4/5*x+3/5*(2*x^2-1)+2/5*(4*x^3-3*x)+1/5*(8*x^4-8*x^2+1) := by
  nlinarith [fejer x, sq_nonneg (4*x^2+2*x-1)]

theorem triple (a b c u v w : ℝ) :
    ((a*b-u*v)*c-(u*b+a*v)*w + ((a*b-u*v)*c+(u*b+a*v)*w) +
    ((a*b+u*v)*c-(u*b-a*v)*w) + ((a*b+u*v)*c+(u*b-a*v)*w))/4 = a*b*c := by ring

theorem uniform (x y z w : ℝ) (hx : 199/100 ≤ x)
    (hy : -(1/2) ≤ y) (hz : -(1/2) ≤ z) (hw : -(1/2) ≤ w) :
    3/25 ≤ (x+y+z+w)/4 := by linarith

theorem reflection (a b u v : ℝ) :
    ((a*b+u*v)-(a*b-u*v))/2=u*v := by ring

theorem perturb (x y e f : ℝ) :
    (x+e)*(y+f)-x*y=e*y+x*f+e*f := by ring

theorem negative (x y z : ℝ) (hx : 3/25 ≤ x) (hy : y ≤ 1/200) (hz : z ≤ 1/200) :
    -x/2+y+z ≤ -(1/20) := by linarith

theorem stepSum (a : ℝ) :
    -2*(1-a)*a = 2*(1-a)-(1-(2*a^2-1)) := by ring

theorem telescope {ι : Type} (s : Finset ι) (a b : ι → ℝ) (x y : ℝ)
    (h : (∑ i ∈ s, b i) = (∑ i ∈ s, a i) + y - x) :
    (∑ i ∈ s, (2*a i-b i)) = (∑ i ∈ s, a i)+x-y := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

#print axioms fejer
#print axioms fejerLower
#print axioms triple
#print axioms uniform
#print axioms reflection
#print axioms perturb
#print axioms negative
#print axioms stepSum
#print axioms telescope

end BOC.HeightMirrorSign
