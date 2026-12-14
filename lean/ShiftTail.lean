import Mathlib

namespace BOC.ShiftTail

theorem one {m z : ℝ} (hm : 0 < m) (hz : z^2 = 1/m) :
    z*(1-(m+1)/m) = -z^3 := by
  rw [pow_succ, hz]
  field_simp
  ring

theorem both {m : ℝ} (hm : 0 < m) (δ : ℝ) :
    (1 - 2*(m+1)/m + (m+1)^2*δ/m)/m =
      -(m+2)/m^2 + (1+1/m)^2*δ := by
  field_simp
  ring

theorem overlap {a b d : ℕ} (hd : 0 < d)
    (ha : a ∣ d) (hb : b ∣ d) (h : d^3 < (a*b)^2) :
    d < (Nat.gcd a b)^2 := by
  have hl := Nat.le_of_dvd hd (Nat.lcm_dvd ha hb)
  rw [← Nat.gcd_mul_lcm, mul_pow] at h
  by_contra! hn
  have H := Nat.mul_le_mul hn (Nat.pow_le_pow_left hl 2)
  exact (not_lt_of_ge (show Nat.gcd a b ^ 2 * Nat.lcm a b ^ 2 ≤ d^3 by
    calc
      _ ≤ d * d^2 := H
      _ = _ := by ring)) h

theorem distance {d g i j : ℕ} (hd : d < g^2)
    (h : g ∣ 2^(j-i) - 1) (hij : i < j) :
    d < 2^(2*(j-i)) := by
  have ht : 1 < (2 : ℕ)^(j-i) :=
    one_lt_pow₀ (by decide) (Nat.sub_ne_zero_of_lt hij)
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) h
  rw [mul_comm 2, pow_mul]
  exact hd.trans_le (Nat.pow_le_pow_left (by omega) 2)

end BOC.ShiftTail
#print axioms BOC.ShiftTail.one
#print axioms BOC.ShiftTail.both
#print axioms BOC.ShiftTail.overlap
#print axioms BOC.ShiftTail.distance
