import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightThinGram

theorem idempotentScale (t x : ℝ) :
    ((t*x)*t)*t=t^3*x := by ring

theorem crossing (u v h : ℝ) (hu : 0 ≤ u) (hh : u ≤ h) :
    (u*v)^2 ≤ h^2*v^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg v)

theorem fourPaths (a b c : ℝ) (hb : b ≤ a) (hc : c ≤ a) :
    2*b+4*c ≤ 6*a := by linarith

theorem combine (a b : ℝ) : (a+b)^2 ≤ 3*a^2/2+3*b^2 := by
  nlinarith [sq_nonneg (a-2*b)]

theorem unionBound (x y A B : ℝ)
    (hx : 5*x ≤ 3*A) (hy : 30*y ≤ B) (hb : 0 ≤ B) :
    3*x/2+3*y ≤ 9*(A+B)/10 := by linarith

theorem dualTrace (q r e : ℝ) (hq : q ≤ r+e) (he : e ≤ r) :
    q ≤ 2*r := by linarith

theorem directional (x y c e : ℝ) (h : 1 < c) (he : e ≤ 1/4)
    (hx : x ≥ c-e) (hy : y ≤ -c+e) : 1 < x-y := by linarith

theorem invertibleChange (x y : ℝ) :
    ((x+y)+(x-y), (x+y)-(x-y)) = (2*x,2*y) := by
  apply Prod.ext <;> simp <;> ring

#print axioms idempotentScale
#print axioms crossing
#print axioms fourPaths
#print axioms combine
#print axioms unionBound
#print axioms dualTrace
#print axioms directional
#print axioms invertibleChange

end BOC.HeightThinGram
