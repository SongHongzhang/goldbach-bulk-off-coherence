import Mathlib

namespace BOC.HeightGroundTit

theorem orderTransfer (p k d : ℕ) (h : d ∣ p-1) (g : d ∣ p*k-1)
    (hp : 1 ≤ p) (hk : 1 ≤ k) : d ∣ k-1 := by
  have e : p*k-1 = (p-1)*k+(k-1) := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.le_mul_of_pos_left k hp
    omega
  rw [e] at g
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h k)).mp g

theorem common (p n i j : ℤ) (h : p ∣ n-i) (g : p ∣ n-j) : p ∣ i-j := by
  convert dvd_sub g h using 1
  ring_nf

theorem squared (y r d : ℕ) (h : Nat.Coprime y r) :
    Nat.gcd ((d*y)^2) ((d*r)^2) = d^2 := by
  rw [mul_pow, mul_pow, Nat.gcd_mul_left, (h.pow 2 2).gcd_eq_one, mul_one]

theorem decode (t : ℝ) (h : 0 < t) (u : t < 1) :
    (1-t)*(1-t^4)-(1-t^2)^2 ≠ 0 := by
  rw [show (1-t)*(1-t^4)-(1-t^2)^2 = -t*(1+t)*(1-t)^3 by ring]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h.ne') (by linarith)) (by positivity)

theorem sign (b : ℝ) (h : b=1 ∨ b=2) : 3-2*b = if b=1 then 1 else -1 := by
  rcases h with rfl | rfl <;> norm_num

theorem loss (r t : ℝ) : (r-1+t) - r = -(1-t) := by ring

#print axioms orderTransfer
#print axioms common
#print axioms squared
#print axioms decode
#print axioms sign
#print axioms loss

end BOC.HeightGroundTit
