import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightBoxRank

theorem onePair (x y : ℝ) :
    (x-y)/2+(y-x)/2=0 := by ring

theorem twoPairs (a b c d : ℝ) :
    ((a-b)/2-(c-d)/2)/2=(a-b-c+d)/4 := by ring

theorem pairedMean (p x s : ℝ) (hp : 0<p) :
    ((p-1)*x-(s-x))/(2*p)=(x-s/p)/2 := by
  field_simp
  ring

theorem threshold (x : ℝ) :
    (1+x)/2-(1-x)/2=x := by ring

theorem mixed (x y : ℝ) :
    (1+x)/2*((1+y)/2)+(1-x)/2*((1-y)/2)-
    ((1+x)/2*((1-y)/2)+(1-x)/2*((1+y)/2))=x*y := by ring

theorem rankCell (x y : ℤ) (hx : x=0 ∨ x=1 ∨ x= -1)
    (hy : y=0 ∨ y=1 ∨ y= -1) :
    (if x*y=1 then (1:ℤ) else 0)-(if x*y= -1 then 1 else 0)=x*y := by
  rcases hx with h|h|h <;> rcases hy with k|k|k <;> rw [h,k] <;> decide

theorem cancelWeight (x y b : ℝ) (hb : 0<b) :
    b^2*(x/b)*(y/b)=x*y := by
  field_simp

theorem signedPair (x y : ℝ) :
    (x+y)^2-(x-y)^2=4*x*y := by ring

theorem rankError (a b c r t : ℝ) (hr : 0 ≤ r)
    (h : a-b ≤ t) (k : b-c ≤ t) : r*(a-c) ≤ 2*r*t := by
  have hh : a-c ≤ 2*t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hh hr]

#print axioms onePair
#print axioms twoPairs
#print axioms pairedMean
#print axioms threshold
#print axioms mixed
#print axioms rankCell
#print axioms cancelWeight
#print axioms signedPair
#print axioms rankError

end BOC.HeightBoxRank
