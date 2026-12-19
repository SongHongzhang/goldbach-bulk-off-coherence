import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPacketSigns

theorem saving (k L r m : ℕ) (hk : k < L)
    (h : L*r ≤ (L-k)*m) : k*(m+r) < L*(m+1) := by
  have h1 : (L-k)*m+k*m = L*m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  nlinarith [Nat.mul_le_mul_right r (Nat.le_of_lt hk)]

theorem support (D p l : ℤ) (hp : p ∣ D) (hl : p ∣ l)
    (a q : ℤ) (eq : D*a-l*q=1) :
    p ∣ 1 := by
  have h := dvd_sub (dvd_mul_of_dvd_left hp a) (dvd_mul_of_dvd_left hl q)
  rwa [eq] at h

theorem tangent (n z y : ℝ) (h : (2*n+z)*y = -n*z)
    (a b : ℕ) :
    (2*n+z)^a * ((2*n+z)*y)^b = (2*n+z)^a * (-n*z)^b := by
  rw [h]

theorem tailNear (K : ℝ) (h : 1 ≤ K) (y : ℝ) (hy : y ≤ K) :
    1+K*y ≤ 2*K^2 := by
  nlinarith

theorem tailFar (K y : ℝ) (h : 1 ≤ K) (hy : K ≤ y) :
    1+K*y ≤ 2*y^2 := by
  nlinarith

theorem outside (y : ℝ) (hy : 0 < y) (m d : ℕ) (h : 4*m ≤ d) :
    (y^2)^m / y^d = 1/y^(d-2*m) := by
  rw [← pow_mul]
  have e : y^d = y^(2*m)*y^(d-2*m) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [e]
  field_simp

theorem gram (A B C : ℝ) (h : 2*B ≤ A) (h' : A ≤ C+B) :
    A ≤ 2*C := by linarith

#print axioms saving
#print axioms support
#print axioms tangent
#print axioms tailNear
#print axioms tailFar
#print axioms outside
#print axioms gram

end BOC.HeightPacketSigns
