import Mathlib

namespace BOC.HeightBlueJay

theorem orderNext (p k d : ℕ) (hp : 1 ≤ p) (h : d ∣ p-1)
    (g : d ∣ p*k) : d ∣ k := by
  have e : p*k = (p-1)*k+k := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.le_mul_of_pos_left k hp
    omega
  rw [e] at g
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h k)).mp g

theorem triangular (q w : ℤ) :
    Matrix.det (!![q, w; 0, q] : Matrix (Fin 2) (Fin 2) ℤ) = q^2 := by
  simp [Matrix.det_fin_two, pow_two]

theorem content (q w : ℕ) :
    Nat.gcd (Nat.gcd q w) (Nat.gcd 0 q) = Nat.gcd q w := by
  rw [Nat.gcd_zero_left, Nat.gcd_eq_left (Nat.gcd_dvd_left q w)]

theorem extra (t : ℝ) (e b : ℕ) (h : b ≤ e) :
    2 - t^b - t^(2*e-b) - (1-t^(2*e)) = (1-t^b)*(1-t^(2*e-b)) := by
  have hx : t^b*t^(2*e-b) = t^(2*e) := by
    rw [← pow_add, show b + (2*e-b) = 2*e by omega]
  linarith only [hx]

theorem direction (a t : ℝ) (h : a = 1 ∨ a = -1) :
    (if a = 1 then 2-2*t else 1-t^2) - (if a = 1 then 1-t^2 else 2-2*t)
      = a*(1-t)^2 := by
  rcases h with rfl | rfl <;> norm_num <;> ring

theorem exactTwo : 4 * (1 - (1:ℝ)/2)^2 = 1 := by norm_num

theorem logError (x : ℝ) (hu : x ≤ 1/2) :
    0 ≤ -Real.log (1-x) - x ∧ -Real.log (1-x) - x ≤ 2*x^2 := by
  have h : 0 < 1-x := by linarith
  have g := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at g
  constructor
  · linarith [Real.log_le_sub_one_of_pos h]
  · have u : (1-x)⁻¹ ≤ 2*x^2+x+1 := by
      rw [inv_le_iff_one_le_mul₀ h]
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
    linarith

#print axioms orderNext
#print axioms triangular
#print axioms content
#print axioms extra
#print axioms direction
#print axioms exactTwo
#print axioms logError

end BOC.HeightBlueJay
