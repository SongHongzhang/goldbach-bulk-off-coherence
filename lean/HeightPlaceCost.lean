import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPlaceCost

theorem greedy (r D u v : ℕ) (hr : r < 1+u) (hd : v ≤ r*D) :
    v ≤ u*D := hd.trans (Nat.mul_le_mul_right _ (by omega))

theorem combine (a b c L D : ℕ) (ha : a ≤ L*D) (hb : b ≤ L)
    (hc : c ≤ L*D) : a+b+c ≤ 2*L*D+L := by linarith

theorem pairs (a b c L : ℕ) (k : a < L) (h : b ≤ 2*a)
    (t : c ≤ b) : c ≤ 2*L := by omega

theorem ratio (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (h : u ≠ v) :
    2 ≤ max u v := by omega

theorem multiple (a b x y : ℤ) (h : b*y=a*x)
    (hy : y%3=0 ∨ b%3=0) (ha : a%3 ≠ 0) : x%3=0 := by
  have hz : a%3*(x%3)%3=0 := by
    rw [← Int.mul_emod,← h,Int.mul_emod]
    rcases hy with hk|hk <;> simp [hk]
  have hh : a%3=1 ∨ a%3=2 := by omega
  rcases hh with k|k <;> rw [k] at hz <;> omega

theorem forced (a b x y : ℤ) (h : b*y=a*x)
    (hb : b%3 ≠ 0) (ha : a%3=0) : y%3=0 :=
  multiple b a y x (by rw [h]) (Or.inr ha) hb

theorem oneClass (x y n : ℤ) (h : (n-x)%5=y%5) :
    (n-y)%5=x%5 := by omega

theorem realLoss (s t z δ : ℝ) (h : s+δ ≤ t)
    (k : t ≤ z*s) : δ ≤ (z-1)*s := by nlinarith

theorem productCost (x y : ℝ) :
    2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

#print axioms greedy
#print axioms combine
#print axioms pairs
#print axioms ratio
#print axioms multiple
#print axioms forced
#print axioms oneClass
#print axioms realLoss
#print axioms productCost

end BOC.HeightPlaceCost
