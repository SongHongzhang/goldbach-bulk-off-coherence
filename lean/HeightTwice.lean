import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightTwice

theorem recurrence (A B C D E : ℤ) :
    (C+D)-(C+B)-(D+E)+(A+B) = A-E := by ring

theorem atThree (f g : ℤ) : f+g-f = g := by ring

theorem atFive (f g j a : ℤ) :
    (f+g)-(f+j)+(j+a)-a = g := by ring

theorem residue (i : ℤ) (h : 2 ≤ i) :
    3 < 6*i-3 ∧ (6*i-3)%3 = 0 ∧ (6*i+3)%3 = 0 := by omega

theorem cancelBlock (a b c : ℤ) :
    (a+(-a), b+(-b), -c+c) = (0,0,0) := by
  simp

theorem constantBlock (a b c : ℤ) :
    (a-c+b-b, a+(-c), a-c-b+b) = (a-c,a-c,a-c) := by
  ext <;> ring

theorem secondDifference (a b c d : ℝ) :
    (b-d)-(a-c) = -(a-2*b+c)-(b-2*c+d) := by ring

theorem backward (f : ℕ → ℤ) (N i : ℕ) :
    (∑ k ∈ Finset.range N, (f (i+2*k) - f (i+2*(k+1)))) =
      f i - f (i+2*N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms recurrence
#print axioms atThree
#print axioms atFive
#print axioms residue
#print axioms cancelBlock
#print axioms constantBlock
#print axioms secondDifference
#print axioms backward

end BOC.HeightTwice
