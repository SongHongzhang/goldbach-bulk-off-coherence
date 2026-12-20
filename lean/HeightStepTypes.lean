import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepTypes

theorem saturate (a b c d : ℝ) (h : b ≤ 2*a) (i : c ≤ b)
    (j : d ≤ 2*c) (k : 4*a ≤ d) :
    b=2*a ∧ c=b ∧ d=2*c ∧ d=4*a := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem rectangle (a b c d x y s t : ℤ)
    (h : a*x=s) (i : b*y=s) (j : c*x=t) (k : d*y=2*t)
    (hy : y ≠ 0) : a*d=2*b*c := by
  apply mul_right_cancel₀ hy
  calc
    a*d*y = a*(d*y) := by ring
    _ = a*(2*(c*x)) := by rw [k,j]
    _ = 2*(a*x)*c := by ring
    _ = 2*b*c*y := by rw [h, ← i]; ring

theorem pattern (a b c d : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1)
    (h : a*c+b*d-a*d-b*c=1) :
    (a=1 ∧ b=0 ∧ c=1 ∧ d=0) ∨ (a=0 ∧ b=1 ∧ c=0 ∧ d=1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

theorem evenEntry (a b : ℤ) (h : a=2*b) : ∃ k : ℤ, a=k+k :=
  ⟨b,by linarith⟩

theorem paired (t u e p r n : ℤ)
    (h : t ≤ u+2*r+3*n) (k : r ≤ 5*e+750*p*n) :
    t-u ≤ 10*e+(1500*p+3)*n := by linarith

theorem oneSide (x y : ℤ) :
    (x+y-2*y,x+y)=(x-y,x+y) := by
  rw [show x+y-2*y=x-y by ring]

theorem switched (x y : ℤ) :
    (x+y,2*x-(x+y))=(x+y,x-y) := by
  rw [show 2*x-(x+y)=x-y by ring]

#print axioms saturate
#print axioms rectangle
#print axioms pattern
#print axioms evenEntry
#print axioms paired
#print axioms oneSide
#print axioms switched

end BOC.HeightStepTypes
