import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace BOC.DivisorTest

theorem select {a t g : ℕ} (ha : Squarefree a) (hga : g ∣ a) (hgt : g ∣ t) :
    (a / g).Coprime t ↔ g = a.gcd t := by
  constructor
  · intro h
    simpa only [Nat.div_mul_cancel hga] using
      (Nat.gcd_mul_of_coprime_of_dvd h hgt).symm
  · rintro rfl
    exact Nat.coprime_div_gcd_of_squarefree ha

theorem leftover {g u t d : ℕ} (hg : 0 < g) (hgt : g ∣ t) (hu : u.Coprime t) :
    t ∣ (g*u)*d ↔ t/g ∣ d := by
  constructor
  · intro h
    have h' : t ∣ u * (g*d) := by rw [mul_left_comm, ← mul_assoc]; exact h
    have hd := hu.symm.dvd_of_dvd_mul_left h'
    exact Nat.dvd_of_mul_dvd_mul_left hg (by rw [Nat.mul_div_cancel' hgt]; exact hd)
  · intro h
    have hd := Nat.mul_dvd_mul_left g h
    rw [Nat.mul_div_cancel' hgt] at hd
    rw [mul_assoc, mul_left_comm]
    exact hd.trans (dvd_mul_left _ _)

/-- No coprimality between the short divisor k and t is needed. -/
theorem modulus {g u t : ℕ} (k : ℕ) (hg : 0 < g) (hgt : g ∣ t) (hu : u.Coprime t) :
    Nat.lcm (g*u*k) t = g*u*Nat.lcm k (t/g) := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left _ _)
    · exact (leftover hg hgt hu).mpr (Nat.dvd_lcm_right _ _)
  · let M := Nat.lcm (g*u*k) t
    have h : g*u*k ∣ M := Nat.dvd_lcm_left _ _
    have ht : t ∣ M := Nat.dvd_lcm_right _ _
    obtain ⟨d,hd⟩ := h
    change g*u*Nat.lcm k (t/g) ∣ M
    rw [hd, mul_assoc (g*u) k d] at ht ⊢
    exact Nat.mul_dvd_mul_left _ (Nat.lcm_dvd (dvd_mul_right _ _) ((leftover hg hgt hu).mp ht))

/-- Summation over g removes the log of the real position and of the free factor. -/
theorem density {t : ℕ} (ht : 1 < t) (u : ℕ) (X : ℝ) :
    (∑ g ∈ t.divisors, (μ g : ℝ) * μ u * (X - log g - log u)) =
      (μ u : ℝ) * Λ t := by
  have hz : ∑ g ∈ t.divisors, (μ g : ℝ) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [ht.ne']
  have term (g : ℕ) : (μ g : ℝ) * μ u * (X - log g - log u) =
      (μ g : ℝ) * ((μ u : ℝ) * (X - log u)) - (μ g : ℝ) * log g * μ u := by ring
  simp_rw [term, sum_sub_distrib, ← sum_mul, hz, sum_moebius_mul_log_eq]
  ring

/-- The signed density of exclusions uses the actual selected primes on this end. -/
theorem sieve {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ℕ) (hr : s.card ≤ r) :
    (∑ a ∈ s.powerset with a.card ≤ r, (-1 : ℝ)^a.card) =
      if s = ∅ then 1 else 0 := by
  rw [filter_true_of_mem (fun a ha => (card_le_card (mem_powerset.mp ha)).trans hr)]
  have h := prod_one_add (f := fun _ => (-1 : ℝ)) s
  simp only [prod_const, add_neg_cancel] at h
  rw [← h]
  split
  · next he => simp [he]
  · next he => exact zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))

end BOC.DivisorTest

#print axioms BOC.DivisorTest.select
#print axioms BOC.DivisorTest.leftover
#print axioms BOC.DivisorTest.modulus
#print axioms BOC.DivisorTest.density
#print axioms BOC.DivisorTest.sieve
