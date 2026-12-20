import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepHalf

theorem half (x y n h : ℤ) (hs : |x+y-n| ≤ h)
    (ha : (2*x < n ∧ 2*y < n) ∨ (n ≤ 2*x ∧ n ≤ 2*y)) :
    |2*x-n| ≤ 2*h ∧ |2*y-n| ≤ 2*h := by
  rw [abs_le] at hs
  rw [abs_le, abs_le]
  omega

theorem odd (a b c d : ℤ) (ha : a%2=0) (hb : b%2=1)
    (hc : c%2=1) (hd : d%2=1) : (a-b-c+d)%2=1 := by omega

theorem cover (p q e k b : ℕ) (h : p ≤ b) (g : b + (q-k) ≤ e) :
    p+q ≤ e+k := by omega

theorem nonzeroRows (r k w p : ℕ) (h : r ≤ k+2*w) (g : 2*k ≤ p+w) :
    2*r ≤ p+5*w := by omega

theorem unit (x y : ℤ) :
    (x+y)-x=y ∧ (-x+y)-y= -x ∧ (x+y)^2+(-x+y)^2=2*(x^2+y^2) := by
  constructor
  · ring
  constructor <;> ring

theorem splitCost (u v : ℕ) :
    (2*u+6*v)+(2*u+2*v)=2*(2*u+4*v) := by omega

theorem bound (r w k : ℕ) (h : 2*r ≤ 5*k+5*w) :
    2*r ≤ 5*(k+w) := by omega

theorem mixed (e b r k z : ℕ) (h : 4*r ≤ e+b+2*z) (g : b ≤ k+z) :
    4*r ≤ e+k+3*z := by omega

#print axioms half
#print axioms odd
#print axioms cover
#print axioms nonzeroRows
#print axioms unit
#print axioms splitCost
#print axioms bound
#print axioms mixed

end BOC.HeightStepHalf
