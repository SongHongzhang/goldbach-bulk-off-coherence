import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPrimeExpand

theorem largePair (p r : ℕ) (h : r ≤ p^6) : p*r ≤ p^7 := by
  rw [pow_succ,mul_comm (p^6)]
  exact Nat.mul_le_mul_left p h

theorem smallPair (p r : ℕ) (hp : p ≤ r) : p*r ≤ r^2 := by
  rw [sq]
  exact Nat.mul_le_mul_right r hp

theorem fibers (N a b p : ℕ) (h : N ≤ a*b) (k : a ≤ p) :
    N ≤ p*b := h.trans (Nat.mul_le_mul_right b k)

theorem cutoff (x t : ℕ) (h : x ≤ t^3) : x^2 ≤ t^6 := by
  simpa only [← pow_mul] using Nat.pow_le_pow_left h 2

theorem moment (z s : ℝ) :
    (z-s)^2=z^2-2*s*z+s^2 := by ring

theorem variance (a b s c : ℝ) (hs : 0 ≤ s)
    (ha : s-c ≤ a) (hb : b ≤ s^2+c*s) :
    b-2*s*a+s^2 ≤ 3*c*s := by
  nlinarith [mul_le_mul_of_nonneg_left ha hs]

theorem missed (p s c : ℝ) (hs : 0 < s)
    (h : p*s^2 ≤ 3*c*s) : p*s ≤ 3*c := by
  apply le_of_mul_le_mul_right _ hs
  nlinarith

theorem newPart (a b u v k : ℝ) (hv : k*v ≤ u) (h : a=k*b) :
    a-u ≤ k*(b-v) := by linarith

theorem expansion (b z M c w : ℝ) (hb : 0 < b) (hc : 0 ≤ c)
    (hi : b*w ≤ c*z) (h : z ≤ M*b) : w ≤ c*M := by
  apply le_of_mul_le_mul_right _ hb
  nlinarith [mul_le_mul_of_nonneg_left h hc]

#print axioms largePair
#print axioms smallPair
#print axioms fibers
#print axioms cutoff
#print axioms moment
#print axioms variance
#print axioms missed
#print axioms newPart
#print axioms expansion

end BOC.HeightPrimeExpand
