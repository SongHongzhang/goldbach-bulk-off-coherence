import Mathlib

namespace BOC.HeightPotoo

theorem pascalTest (m p : ℕ) [Fact p.Prime] :
    Nat.choose m (p-1) ≡ (if p ∣ m+1 then 1 else 0) [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hk : p-1 < p := by omega
  refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
  rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one]
  have hr := Nat.mod_lt m hp
  have he : p ∣ m+1 ↔ m%p = p-1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    by_cases hp1 : p = 1
    · subst p
      simp
    rw [Nat.mod_eq_of_lt (show 1 < p by omega)]
    by_cases h : m%p+1 < p
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [show m%p+1 = p by omega, Nat.mod_self]
      omega
  split_ifs with ht
  · rw [he.mp ht, Nat.choose_self]
  · rw [Nat.choose_eq_zero_of_lt (show m%p < p-1 by have := mt he.mpr ht; omega)]

theorem twoFlags (p a b : ℕ) (hp : 2 < p) (ha : a ≤ 1) (hb : b ≤ 1) :
    p ∣ a + b ↔ a=0 ∧ b=0 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (show a+b<p by omega)]
  omega

open Finset

theorem inverseSum {R : Type*} [CommRing R] [IsDomain R]
    (z : R) (k c : ℕ) (hz : z ≠ 1) (h : z^(k*c)=z) :
    (∑ j ∈ range k, z^j) * (∑ i ∈ range c, (z^k)^i) = 1 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
  rw [mul_right_comm, geom_sum_mul, mul_comm, geom_sum_mul, ← pow_mul, h, one_mul]

theorem residual (d s q : ℤ) :
    d*(s*(q+1)^2+(d-s)*q^2)-(d*q+s)^2 = s*(d-s) := by ring

theorem averagePrice (d s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hd : 0 ≤ d) :
    s*(d-s) ≤ d*t := by nlinarith

theorem heightError (x e : ℝ) (hx : 0 ≤ x) (he : 0 ≤ e) :
    x-x^2 ≤ Real.log (1+x+e) ∧ Real.log (1+x+e) ≤ x+e := by
  constructor
  · have h : Real.log (1+x) ≤ Real.log (1+x+e) :=
      Real.log_le_log (by linarith) (by linarith)
    have t := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+x by linarith))
    rw [Real.log_inv] at t
    have u : (1+x)⁻¹ ≤ 1-x+x^2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [pow_nonneg hx 3]
    linarith
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x+e by linarith)]

#print axioms pascalTest
#print axioms twoFlags
#print axioms inverseSum
#print axioms residual
#print axioms averagePrice
#print axioms heightError

end BOC.HeightPotoo
