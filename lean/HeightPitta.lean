import Mathlib

namespace BOC.HeightPitta

theorem shiftedGcd (Q y x a : ℕ) (h : Nat.Coprime x a) :
    Nat.gcd (Nat.gcd Q (y*x)) (Nat.gcd Q (y*a)) = Nat.gcd Q y := by
  rw [← Nat.gcd_assoc, Nat.gcd_assoc Q (y*x) Q, Nat.gcd_comm (y*x) Q,
    ← Nat.gcd_assoc Q Q (y*x), Nat.gcd_self, Nat.gcd_assoc, Nat.gcd_mul_left,
    h.gcd_eq_one, mul_one]

theorem neighbor (x g : ℕ) (h : Nat.Coprime x (2*g)) :
    Nat.Coprime x (x+2*g) := by
  simpa using h

theorem uniqueHit (x h i j p : ℕ) (hp : p.Prime) (hh : ¬ p ∣ h)
    (hi : i < p) (hj : j < p)
    (a : p ∣ x+i*h) (b : p ∣ x+j*h) : i=j := by
  wlog he : i ≤ j generalizing i j
  · exact (this j i hj hi b a (by omega)).symm
  have t : p ∣ (j-i)*h := by
    rw [Nat.sub_mul, ← Nat.add_sub_add_left x (j*h) (i*h)]
    exact Nat.dvd_sub b a
  have t' := (hp.dvd_mul.mp t).resolve_right hh
  have e := Nat.eq_zero_of_dvd_of_lt t' (show j-i < p by omega)
  omega

theorem coeff (p k i : ℕ) (hp : p.Prime) (hi : i ≤ k) (hk : k < p) :
    ¬ p ∣ Nat.choose k i := by
  intro hd
  have h' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd (Nat.factorial i))
    (Nat.factorial (k-i))
  rw [Nat.choose_mul_factorial_mul_factorial hi, hp.dvd_factorial] at h'
  omega

theorem unionFlag (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (h : a*b=0) : a-b=0 ↔ a=0 ∧ b=0 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at *

theorem markError (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1)
    (hv' : v ≤ 1) (e : ℝ) (he : u ≤ e ∨ v ≤ e) : 0 ≤ u*v ∧ u*v ≤ e := by
  constructor
  · positivity
  rcases he with h|h <;> nlinarith

#print axioms shiftedGcd
#print axioms neighbor
#print axioms uniqueHit
#print axioms coeff
#print axioms unionFlag
#print axioms markError
end BOC.HeightPitta
