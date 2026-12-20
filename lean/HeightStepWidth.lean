import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepWidth

theorem flag (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a+b-1)^2=a*b+(1-a)*(1-b) ∧
    (a+b-1=0 ↔ a ≠ b) ∧ (a+b-1=1 ∨ a+b-1=0 ∨ a+b-1= -1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem linear (a b : ℤ) : a+b-1=a*b-(1-a)*(1-b) := by ring

theorem test (a b x : ℤ) : (-x+a*x+b*x)=(a+b-1)*x := by ring

theorem comparison (p q e f t s : ℝ) :
    ((p+e)-(q+f)-s)-(p-q-(s-t))=e-f-t := by ring

theorem safe (e f t u : ℝ) (he : e ≤ u) (hf : 0 ≤ f) (ht : -u ≤ t) :
    e-f-t ≤ 2*u := by linarith

theorem absorb (e f t : ℝ) (he : e ≤ t) (hf : 0 ≤ f) :
    e-f-t ≤ 0 := by linarith

theorem critical (x y l : ℝ) (hl : 0 ≤ l) (hx : 0 ≤ x) (hy : 4*x ≤ y) :
    16*l*x^2 ≤ l*y^2 := by
  have h : 16*x^2 ≤ y^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hl]

theorem constant (c l : ℝ) : (2*l)*(4*c)^2 = 32*l*c^2 := by ring

theorem close (r j e : ℝ) (hr : -1/2304 ≤ r) (h : r-j ≤ e)
    (he : e ≤ 1/2304) : -1/1152 ≤ j := by linarith

#print axioms flag
#print axioms linear
#print axioms test
#print axioms comparison
#print axioms safe
#print axioms absorb
#print axioms critical
#print axioms constant
#print axioms close

end BOC.HeightStepWidth
