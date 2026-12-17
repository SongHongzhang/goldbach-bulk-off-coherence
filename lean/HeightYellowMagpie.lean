import Mathlib

namespace BOC.HeightYellowMagpie

theorem shifted (g d r m : ℕ) (h : g ∣ m) (e : d ∣ r) :
    g*d ∣ m*r := mul_dvd_mul h e

theorem left (p x y n : ℤ) (h : x+y=n) (hx : p ∣ x) (hy : p ∣ y) :
    p ∣ n := h ▸ dvd_add hx hy

theorem right (p y u v : ℤ) (ha : p ∣ y+u) (hb : p ∣ y+v) :
    p ∣ u-v := by simpa using dvd_sub ha hb

theorem layer (q r d : ℕ) (hp : 0 < d.gcd r) (hd : d ∣ q*r) :
    d / d.gcd r ∣ q := by

  have hc := Nat.coprime_div_gcd_div_gcd hp
  apply hc.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d r), mul_left_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d r)]
  exact hd

theorem tail {ι : Type*} (s : Finset ι) (f : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, t ≤ f i) :
    (s.card : ℝ)*t ≤ ∑ i ∈ s, f i := by
  simpa using Finset.sum_le_sum hf

theorem rowLoss (m j : ℕ) (h : j ≤ m) :
    13*(m-j) + 10*j = 13*m - 3*j := by omega

theorem goal (B t k : ℝ) (hb : 0 < B) (ht : t ≤ B) (hk : k ≤ B) :
    10*B + k < 13*B-t := by linarith

#print axioms shifted
#print axioms left
#print axioms right
#print axioms layer
#print axioms tail
#print axioms rowLoss
#print axioms goal

end BOC.HeightYellowMagpie
