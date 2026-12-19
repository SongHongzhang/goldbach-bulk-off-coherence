import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightOrbitLift

theorem volume (s h u r : ℝ) (h₁ : 0 < h) (h₂ : 1 ≤ s - h*u)
    (h₃ : s ≤ h*r) : u < r := by
  by_contra! h₄
  nlinarith

theorem translate (i j R : ℕ) (a T : ℕ) (hi : i < R) (hj : j < 2*T*R)
    (ha : a ≤ 2*T) : a*i+j < 4*T*R := by
  nlinarith [Nat.mul_le_mul ha hi.le]

theorem divideAway (z b c a d : ℝ) (h : a*d*z = c*(a*b)) (ha : a ≠ 0) :
    d*z = c*b := by
  apply mul_left_cancel₀ ha
  rw [← mul_assoc, h]
  ring

theorem clearFraction (p q s t : ℕ) (h : q ≤ t) (k : s ≤ 2*t) (a : p ≤ 6*t) :
    p+q+s ≤ 9*t := by omega

theorem orderGrowth (a t k : ℕ) (ha : 1 < a)
    (hk : a*t ≤ k) (ht : 0 < t) : t < k := by nlinarith

theorem exponentPair (a b c d : ℕ) (x y : ℝ)
    (h : x^b=y^a) (g : x^d=y^c) : x^(b*c)=x^(d*a) := by
  rw [pow_mul,h,pow_mul x,g,← pow_mul,← pow_mul,mul_comm a c]

theorem collisions (u v w s : ℕ) (h : u ≤ v+w) (k : 2*w ≤ u) (j : s ≤ u) :
    s ≤ 2*v := by omega

theorem bound (T M R D a : ℝ) (ht : 0 < T)
    (lo : D*T*T ≤ M*a) (hi : M ≤ T*R) (ha : 0 ≤ a) :
    D*T ≤ R*a := by
  apply le_of_mul_le_mul_right _ ht
  nlinarith [mul_le_mul_of_nonneg_right hi ha]

#print axioms volume
#print axioms translate
#print axioms divideAway
#print axioms clearFraction
#print axioms orderGrowth
#print axioms exponentPair
#print axioms collisions
#print axioms bound

end BOC.HeightOrbitLift
