import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightSparseBlock

theorem pathRow (x : ℝ) :
    x^2+(x+x)^2+x^2=3*(x^2+x^2) := by ring

theorem pathCol (x : ℝ) :
    (x+2*x)^2+(2*x+x)^2=3*(x^2+(2*x)^2+x^2) := by ring

theorem smallGap (x y : ℝ) :
    x^2+y^2 ≤ 3*(y^2+(x+y)^2) := by
  nlinarith [sq_nonneg (x+2*y),sq_nonneg (x+y)]

theorem starGap (x y : ℝ) :
    (x+y-x)^2+(x+y-y)^2=x^2+y^2 := by ring

theorem cycleGap (x y : ℝ) :
    ((x+y)+(x-y)-x)^2+((x+y)-(x-y)-y)^2=x^2+y^2 := by ring

theorem deficit (a b e c : ℝ) (h : b+c ≤ a) (k : a-e ≤ b) :
    c ≤ e := by linarith

theorem project (a b c e : ℝ) (h : a ≤ b+c*e) :
    a-c*e ≤ b := by linarith

theorem nearCost (x y z : ℝ) (h : x^2 ≤ z) (k : y^2 ≤ z) :
    (x^2+y^2)/2 ≤ z := by linarith

theorem model (a : ℤ) :
    (a-1)^2+1+(-a-1)^2=a^2+(-a)^2+3 := by ring

theorem shifted (a : ℤ) (h : a%3=0) :
    (a-1)%3≠0 ∧ (-a-1)%3≠0 ∧ (a-1+1)%3=0 ∧ (-a-1+1)%3=0 := by omega

#print axioms pathRow
#print axioms pathCol
#print axioms smallGap
#print axioms starGap
#print axioms cycleGap
#print axioms deficit
#print axioms project
#print axioms nearCost
#print axioms model
#print axioms shifted

end BOC.HeightSparseBlock
