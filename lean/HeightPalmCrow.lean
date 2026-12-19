import Mathlib

namespace BOC.HeightPalmCrow

theorem separation (a b : ℕ) (ha : a ≤ 2) (h : 0 < a+b) :
    2*a ≠ 3*b := by omega

theorem high (a b : ℕ) (h : 0 < a+b) : 2 ≤ max (2*a) (3*b) := by omega

theorem noncancel (p x y : ℤ) (hx : ¬ p ∣ x) (hy : p ∣ y) :
    ¬ p ∣ x-y := by
  intro h
  exact hx (by simpa using dvd_add h hy)

theorem coarse (p n : ℕ) (h : n < p^3) (d : p^3 ∣ n) (hn : 0 < n) :
    False := (not_lt_of_ge (Nat.le_of_dvd hn d)) h

theorem lifted (q r j : ℕ) (hr : r ∣ q) (h : q ∣ j*r) (h0 : 0 < r) :
    q/r ∣ j := by
  apply Nat.dvd_of_mul_dvd_mul_right h0
  rw [Nat.div_mul_cancel hr]
  exact h

theorem numerator (a b c d : ℤ) :
    a^2*d^3-c^3*b^2 = a*a*d*d*d-c*c*c*b*b := by ring

theorem reflected (x y : ℝ) : 4*x*y=(x+y)^2-(x-y)^2 := by ring

theorem negative (x : ℝ) (h : x ≠ 0) : x*(-x) < 0 := by nlinarith [sq_pos_of_ne_zero h]

theorem nearest (x u : ℝ) (h : |x-u| < 1/2) : u-1/2 < x ∧ x < u+1/2 := by
  rcases abs_lt.mp h with ⟨a,b⟩
  constructor <;> linarith

#print axioms separation
#print axioms high
#print axioms noncancel
#print axioms coarse
#print axioms lifted
#print axioms numerator
#print axioms reflected
#print axioms negative
#print axioms nearest

end BOC.HeightPalmCrow
