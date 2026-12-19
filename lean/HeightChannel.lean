import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightChannel

theorem roundedBudget (L : ℕ) (h : 60 ≤ L) :
    12*((2*L+4)/5) ≤ 5*L := by omega

theorem degrees (L k u : ℕ) (h : 12*k ≤ 5*L) (hl : 0 < L) :
    k*(24*u) < L*(10*u+1) := by
  nlinarith [Nat.mul_le_mul_right (2*u) h]

theorem mask (q a l : ℤ) (h : l = 0 ∨ l = 1 ∨ l = 3 ∨ l = 4)
    (eq : 6*a-l*q=1) : l=1 ∧ q%6=5 := by
  rcases h with h | h | h | h <;> subst l <;> omega

theorem noOtherLift (a b q : ℤ) (h : 6*a-q=1) (g : 6*b-q=1) :
    a=b := by omega

theorem mainSpacing (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x+1)/(6*x)-(y+1)/(6*y)=(y-x)/(6*x*y) := by
  field_simp
  ring

theorem rescale (M q y r : ℝ) (hy : y ≠ 0) (hq : q ≠ 0) :
    M*(r/(6*q)-1/(6*y))-(r-1) =
      r*((M-6*q)/(6*q))-(M-6*y)/(6*y) := by
  field_simp
  ring

theorem margin (u : ℕ) :
    24*u-10*u = 14*u ∧ 14*u-11*u=3*u ∧ 11*u-10*u=u := by omega

theorem absorb (D error scale G : ℝ)
    (h : D ≤ scale*G+error) (he : 2*error ≤ D) :
    D ≤ 2*scale*G := by linarith

#print axioms roundedBudget
#print axioms degrees
#print axioms mask
#print axioms noOtherLift
#print axioms mainSpacing
#print axioms rescale
#print axioms margin
#print axioms absorb

end BOC.HeightChannel
