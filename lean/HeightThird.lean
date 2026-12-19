import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightThird

theorem topThree (x : ℤ) (h : 5 ≤ x) :
    (x % 3 = 0 ∧ x ≠ 3) ∨ ((x+2)%3 = 0 ∧ x+2 ≠ 3) ∨
    ((x+4)%3 = 0 ∧ x+4 ≠ 3) := by omega

theorem twoSteps (x : ℤ) :
    (x-2)%3 ≠ x%3 ∧ (x+2)%3 ≠ x%3 := by omega

theorem nearThree {A : Type} [AddCommGroup A] (x y z : A)
    (h : x+y = 0) (k : y+z = 0) (hz : z=0) : x=0 := by
  rw [hz,add_zero] at k
  simpa only [k,add_zero] using h

theorem separatedEnds (x n : ℤ) (hn : 16 < n)
    (h : x-2 = 3 ∨ x-2 = n-3) : x+2 ≠ 3 ∧ x+2 ≠ n-3 := by omega

theorem budget (k L M d : ℕ) (h : 2*L*M ≤ k*(5*M+d))
    (small : L*d < M) : 2*L ≤ 5*k := by
  by_contra! hlt
  have hk : k ≤ L := by omega
  have hd := Nat.mul_le_mul_right d hk
  have hm := Nat.mul_le_mul_right M (show 5*k+1 ≤ 2*L by omega)
  nlinarith

theorem packFive (L : ℕ) :
    2*(L/5) + ((L%5)+1)/2 = (2*L+4)/5 := by omega

theorem packThree (L : ℕ) : L ≤ 3*((L+2)/3) := by omega

theorem combine (a b c d : ℤ) (k : ℤ) :
    (a-b)*(k+c) + (a-b)*(d-k) = (a-b)*(c+d) := by ring

theorem twoChains (a b c u : ℤ)
    (h : a + u*b = 0) (g : c + u*a = 0) :
    a = -u*b ∧ c = u^2*b := by
  constructor
  · linarith
  · nlinarith [congrArg (fun x => u*x) h]

#print axioms topThree
#print axioms twoSteps
#print axioms nearThree
#print axioms separatedEnds
#print axioms budget
#print axioms packFive
#print axioms packThree
#print axioms combine
#print axioms twoChains

end BOC.HeightThird
