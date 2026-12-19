import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepEdge

theorem doubleStep (b x y : ℝ) :
    2*((b+y)/2-x)=(y-b)-2*(x-b) := by ring

theorem crossStep (b x y z : ℝ) :
    (z-x)-(z-y)=(y-b)-(x-b) := by ring

theorem sumEdges (u a : ℕ → ℝ) (k : ℕ)
    (h : ∀ i < k, 2*a i=u (i+1)-2*u i) :
    ∑ i ∈ Finset.range (k+1), u i =
      2*u k-u 0-2*∑ i ∈ Finset.range k, a i := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => h i (by omega)), Finset.sum_range_succ]
    linarith [h k (by omega)]

theorem upperFirst (u : ℕ → ℝ) (e : ℝ) (k : ℕ)
    (h : ∀ i < k, 2*(u i-2*e) ≤ u (i+1)-2*e) :
    2^k*(u 0-2*e) ≤ u k-2*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    linarith [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem endpoint (x y e m : ℝ) (hm : 0<m)
    (a : (m+1)*(x-2*e) ≤ y-2*e) (b : y-x ≤ 2*e) :
    x ≤ 2*e+2*e/m := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hm]
  linarith

theorem solve (x y t a s m : ℝ) (hm : 0<m)
    (e : y=(m+1)*x+t) (r : s=2*y-x-2*a) :
    s=(2+1/m)*(y-x)-2*a-t/m := by
  field_simp
  rw [r, e]
  ring

theorem sharp (x : ℝ) :
    (-2+2*x)/2-x= -1 := by ring

theorem drift (x y z : ℝ) :
    (y-x)+(z-y) = z-x := by ring

theorem pass (j a r e : ℝ) (h : 2*a-j≤e) (g : r-a≤e)
    (b : -(1/4608:ℝ)≤r) (d : 3*e≤1/2304) :
    -1/1152≤j := by linarith

#print axioms doubleStep
#print axioms crossStep
#print axioms sumEdges
#print axioms upperFirst
#print axioms endpoint
#print axioms solve
#print axioms sharp
#print axioms drift
#print axioms pass

end BOC.HeightStepEdge
