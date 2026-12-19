import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightBucketMass

theorem mirror (x y : ℤ) (h : (x+y)%3=0) (k : x%3 ≠ 0) :
    (x-y)%3 ≠ 0 := by omega

theorem nontrivial (h : ℤ) (k : h%5 ≠ 0) : (2*h)%5 ≠ 0 := by omega

theorem complementary (n p a b ε δ : ℝ)
    (ht : p-n ≤ ε) (hs : a-b ≤ -δ) :
    δ-ε ≤ (n-a)-(p-b) := by linarith

theorem swapZero (x y w : ℝ) : w*x*y+w*x*(-y)=0 := by ring

theorem keepMean (u v w δ : ℝ) (h : u+v=w) (a : u ≤ -δ) (b : 0 ≤ w) :
    δ ≤ v := by linarith

theorem deleteCost (n p d r : ℝ) (h : r ≤ n-p) (a : n-d ≤ p) : r ≤ d := by
  linarith

theorem defect (x y z : ℝ) (h : y ≤ x) :
    y+z-x ≤ z := by linarith

theorem sparse (k L D N : ℕ) (h : k < L) (d : D ≥ 1)
    (hN : N ≤ k*D^2+k*D) : N ≤ 2*L*D^2 := by
  have le : D ≤ D^2 := by nlinarith
  have a := Nat.mul_le_mul (Nat.le_of_lt h) le
  have b := Nat.mul_le_mul_right (D^2) (Nat.le_of_lt h)
  nlinarith

theorem splitBudget (L D T : ℕ) (h : D ≤ L*T) :
    2*L*D^2 ≤ 2*L^3*T^2 := by
  calc
    _ ≤ 2*L*(L*T)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

#print axioms mirror
#print axioms nontrivial
#print axioms complementary
#print axioms swapZero
#print axioms keepMean
#print axioms deleteCost
#print axioms defect
#print axioms sparse
#print axioms splitBudget

end BOC.HeightBucketMass
