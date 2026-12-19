import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightSeparated

theorem rankCost (r L M c d : ℕ) (h : L*M ≤ r*(c*M+d))
    (small : L*d < M) (hc : 0 < c) : L ≤ r*c := by
  by_contra! hlt
  have hr : r ≤ L := by nlinarith
  have hd := Nat.mul_le_mul_right d hr
  have hm := Nat.mul_le_mul_right M (show r*c+1 ≤ L by omega)
  nlinarith

theorem ceilingCost (r L : ℕ) (h : L ≤ r*2) : (L+1)/2 ≤ r := by omega

theorem twoOutputRows (L : ℕ) : L ≤ ((L+1)/2)*2 := by omega

theorem noOverlap (x y : ℤ) :
    2*x+1-1 ≠ 2*y+1-2 ∧ 2*x+1+1 ≠ 2*y+1+2 := by omega

theorem oddToEven (x : ℤ) :
    (2*x+1-1)%2 = 0 ∧ (2*x+1+1)%2 = 0 := by omega

theorem flipAfterDifference (u v e : ℤ) :
    e*v-e*u = -(e*(u-v)) := by ring

theorem dualPair (x y a b : ℤ) :
    x*a + y*b = (x*1+y*0)*a + (x*0+y*1)*b := by ring

theorem rareWeight (s b n : ℝ) (hb : 0 ≤ b) (hs : s ≤ n)
    (h : 0 ≤ n) : s * (b*n) ≤ b*n^2 := by
  nlinarith [mul_le_mul_of_nonneg_right hs (mul_nonneg hb h)]

theorem directDominance (x a b : ℝ) (hx : 0 < x)
    (h : b < a) : 0 < a*x - b*x := by
  nlinarith [mul_pos (sub_pos.mpr h) hx]

#print axioms rankCost
#print axioms ceilingCost
#print axioms twoOutputRows
#print axioms noOverlap
#print axioms oddToEven
#print axioms flipAfterDifference
#print axioms dualPair
#print axioms rareWeight
#print axioms directDominance

end BOC.HeightSeparated
