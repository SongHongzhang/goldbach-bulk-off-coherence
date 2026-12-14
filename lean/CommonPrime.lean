import Mathlib

namespace BOC.CommonPrime

theorem cross {P a b l m : ℕ} (hl : l*b < P) (hm : m*a < P)
    (h : l*b ≡ m*a [MOD P]) : l*b = m*a := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hm] at h

theorem noMinus {P a b l m : ℕ} (hl : 0 < l*b) (hm : l*b + m*a < P)
    (h : l*b + m*a ≡ 0 [MOD P]) : False := by
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hm, Nat.zero_mod] at h
  omega

theorem ray {a b l m : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (he : l*b = m*a) : ∃ k : ℕ, l = k*a ∧ m = k*b := by
  have hd : a ∣ l*b := by rw [he]; exact dvd_mul_left a m
  obtain ⟨k,hk⟩ := hab.dvd_of_dvd_mul_right hd
  refine ⟨k, hk.trans (mul_comm a k), Nat.eq_of_mul_eq_mul_right ha ?_⟩
  rw [← he, hk]
  ring

theorem step {a b l m i j : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hl : i < l) (hm : j ≤ m) (he : l*b+j*a = i*b+m*a) :
    a+b ≤ l+m-(i+j) := by
  have he' : (l-i)*b = (m-j)*a := by rw [Nat.sub_mul, Nat.sub_mul]; omega
  obtain ⟨k,hk,hj⟩ := ray ha hab he'
  have h : k ≠ 0 := by intro e; rw [e,zero_mul] at hk; omega
  have := Nat.mul_le_mul_right a (by omega : 1 ≤ k)
  have := Nat.mul_le_mul_right b (by omega : 1 ≤ k)
  omega

theorem middle {v a b l m k : ℕ} (he : a+b=v)
    (hl : l=k*a) (hm : m=k*b) (hs : l+m < 3*v)
    (hp : 0 < l) : k = 1 ∨ k = 2 := by
  have h : k*v = l+m := by rw [← he,mul_add,hl,hm]
  have hk : k < 3 := lt_of_mul_lt_mul_right (by omega : k*v < 3*v) (by omega)
  interval_cases k <;> simp_all

theorem sign {s e u : ℝ} (hs : s^2 = 1) (he : e = -s) :
    u + s*e*u = 0 := by
  rw [he]
  linear_combination -u*hs

theorem normMass (s a b : ℝ) (hs : s^2 = 1) :
    a+a*s^2+b/4+b*s^2/4 = 2*(a+b/4) := by rw [hs]; ring

theorem combine (a t x y : ℝ) :
    (1-t)^2*x^2 + (2*a)*(1/(2*a))^2*y^2 =
    (1-t)^2*x^2 + (1/(2*a))*y^2 := by
  by_cases h : a = 0
  · simp [h]
  field_simp

open Finset

theorem pairing {P : ℕ} [NeZero P] (s t : Finset (ZMod P))
    (w z : ZMod P → ℂ) (hs : ∀ a ∈ s, IsUnit a) :
    ∑ χ : DirichletCharacter ℂ P, (∑ a ∈ s, w a * χ a⁻¹) * (∑ b ∈ t, z b * χ b) =
      ∑ b ∈ t, z b * (if b ∈ s then w b * (P.totient : ℂ) else 0) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [← mul_assoc, sum_mul]
  calc
    _ = z b * ∑ χ : DirichletCharacter ℂ P, ∑ a ∈ s, w a * (χ a⁻¹ * χ b) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro χ _
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum]
      congr 1
      calc
        _ = ∑ a ∈ s, w a * (if a = b then (P.totient : ℂ) else 0) := by
          refine sum_congr rfl fun a ha => ?_
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hs a ha)]
        _ = _ := by simp [mul_ite]

end BOC.CommonPrime
#print axioms BOC.CommonPrime.cross
#print axioms BOC.CommonPrime.noMinus
#print axioms BOC.CommonPrime.ray
#print axioms BOC.CommonPrime.step
#print axioms BOC.CommonPrime.middle
#print axioms BOC.CommonPrime.sign
#print axioms BOC.CommonPrime.normMass
#print axioms BOC.CommonPrime.combine
#print axioms BOC.CommonPrime.pairing
