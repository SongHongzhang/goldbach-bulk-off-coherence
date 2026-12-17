import Mathlib

namespace BOC.HeightAmakihi

open Finset

theorem filter (z : ℂ) (k : ℕ) (h : z^k = 1) :
    ∑ i ∈ range k, z^i = if z = 1 then (k : ℂ) else 0 := by
  split
  next hh => simp [hh]
  next hh =>
    have u := geom_sum_mul z k
    rw [h, sub_self] at u
    exact (mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr hh)

theorem parity (x : ℝ) (k j : ℕ) (hk : Even k) :
    (-x)^(1+j*k) = -(x^(1+j*k)) := by
  have h : Even (j*k) := hk.mul_left j
  rw [pow_add, pow_add, h.neg_pow, pow_one, pow_one, neg_mul]

theorem normalized (a b r m h v : ℝ) (hm : m ≠ 0) (hh : h ≠ 0)
    (hr : r ≠ 0) : h^2/m^2 * (a*m^2*v/(h*r)) * b = a*b*h*v/r := by
  field_simp

theorem moment (x e b : ℝ) (k : ℕ) (hx : 0 ≤ x) (he : 0 ≤ e)
    (hb : x ≤ b) :
    (x+e)^k ≤ (b+e)^k :=
  pow_le_pow_left₀ (by linarith) (by linarith) k

theorem sign (a b c d : ℝ) (h : a ≥ c*d) (g : b ≤ d)
    (hc : 2 ≤ c) (hd : 0 ≤ d) :
    a-b ≥ c*d/2 := by nlinarith

theorem ratio (r : ℕ) :
    (2:ℝ)^(r+2) / (Nat.factorial (r+2) : ℝ) =
    (2:ℝ)^r / (Nat.factorial r : ℝ) * (4 / ((r+1:ℝ)*(r+2))) := by
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_add]
  push_cast
  field_simp
  ring

#print axioms filter
#print axioms parity
#print axioms normalized
#print axioms moment
#print axioms sign
#print axioms ratio

end BOC.HeightAmakihi
