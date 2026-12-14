import Mathlib

namespace BOC.RadLift

open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius

theorem support {v r d : ℕ} (hv : 0 < v) (hr : 0 < r)
    (h : radical v ∣ r) (hd : d ∣ v*r) (hu : μ (v*r/d) ≠ 0) :
    v ∣ d := by
  have hs := moebius_ne_zero_iff_squarefree.mp hu
  have hp : v ∣ r^v := (Nat.dvd_radical_pow_self hv.ne').trans (pow_dvd_pow_of_dvd h _)
  have hc : v*r/d ∣ r^(v+1) := by
    rw [pow_succ]
    exact (Nat.div_dvd_of_dvd hd).trans (Nat.mul_dvd_mul_right hp r)
  have he : v*r/d ∣ r := (hs.dvd_pow_iff_dvd (by omega : v+1 ≠ 0)).mp hc
  apply (Nat.mul_dvd_mul_iff_right hr).mp
  exact (Nat.mul_div_cancel' hd) ▸ Nat.mul_dvd_mul_left d he

theorem unique {v r d t : ℕ} (hv : 0 < v) (hr : 0 < r)
    (h : radical v ∣ r) (hd : d ∣ v*r) (hu : μ (v*r/d) ≠ 0)
    (ht : d ∣ t) (lo : 0 < t) (hi : t < 2*v) : d = v ∧ t = v := by
  have ha := support hv hr h hd hu
  have hb : v ∣ t := ha.trans ht
  have hc : t = v := by
    obtain ⟨k,hk⟩ := hb
    by_cases e : k ≤ 1
    · interval_cases k <;> simp_all
    · have := Nat.mul_le_mul_left v (by omega : 2 ≤ k)
      omega
  exact ⟨Nat.dvd_antisymm (hc ▸ ht) ha, hc⟩

theorem isolate {v r t : ℕ} (hv : 0 < v) (hr : 0 < r)
    (h : radical v ∣ r) (lo : 0 < t) (hi : t < 2*v) (f : ℕ → ℤ) :
    ∑ d ∈ (v*r).divisors, (if d ∣ t then f d * μ (v*r/d) else 0) =
    if t = v then f v * μ r else 0 := by
  have mem : v ∈ (v*r).divisors := Nat.mem_divisors.mpr
    ⟨dvd_mul_right _ _, (mul_pos hv hr).ne'⟩
  rw [sum_eq_single_of_mem v mem]
  · rw [Nat.mul_div_cancel_left _ hv]
    by_cases e : t = v
    · simp [e]
    have hn : ¬v ∣ t := by
      intro ht
      obtain ⟨k,hk⟩ := ht
      by_cases j : k ≤ 1
      · interval_cases k <;> simp_all
      · have := Nat.mul_le_mul_left v (by omega : 2 ≤ k)
        omega
    rw [ite_eq_right hn, ite_eq_right e]
  · intro d hd hn
    split
    next ht =>
      have hz : μ (v*r/d) = 0 := by
        by_contra hu
        exact hn (unique hv hr h (Nat.mem_divisors.mp hd).1 hu ht lo hi).1
      rw [hz, mul_zero]
    next => rfl

theorem sign {r : ℕ} (hr : Squarefree r) (a : ℤ) : μ r * (a * μ r) = a := by
  calc
    _ = a * μ r ^ 2 := by ring
    _ = a := by rw [moebius_sq_eq_one_of_squarefree hr, mul_one]

theorem cancel {R : Type*} [Field R] {a : R} (ha : a ≠ 0) (k : ℕ) :
    (1-(a^k)⁻¹*a^k) = 0 := by rw [inv_mul_cancel₀ (pow_ne_zero _ ha), sub_self]

theorem balance {v : ℝ} (hv : 0 < v) (a : ℝ) :
    v^2 * ((a/v^4) * v) = a/v := by field_simp

end BOC.RadLift
#print axioms BOC.RadLift.support
#print axioms BOC.RadLift.unique
#print axioms BOC.RadLift.isolate
#print axioms BOC.RadLift.sign
#print axioms BOC.RadLift.cancel
#print axioms BOC.RadLift.balance
