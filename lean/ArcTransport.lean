import Mathlib

namespace BOC.ArcTransport
open Finset

theorem runs {ι : Type*} (s : Finset ι) (a : ι → ℕ) {m r : ℕ}
    (hm : 0 < m) (hr : s.card ≤ r+1) :
    m * (∑ i ∈ s, a i) ≤
      (m-1)*((∑ i ∈ s, a i)+r) + m * (∑ i ∈ s, a i / m) + (m-1) := by
  have h : ∑ i ∈ s, a i ≤ ∑ i ∈ s, (m * (a i / m) + (m-1)) := by
    apply sum_le_sum
    intro i _
    have he := Nat.mod_add_div (a i) m
    have ht := Nat.mod_lt (a i) hm
    omega
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
  have h₁ := Nat.mul_le_mul_right (m-1) hr
  have h₂ := Nat.sub_add_cancel hm
  nlinarith only [h, h₁, congrArg (fun t => t * (∑ i ∈ s, a i)) h₂]

theorem inverse {R : Type*} [NonUnitalRing R] (d e a u : R)
    (hd : d = e + a*d) (hu : u = a + u*a) : d = e + u*e := by
  have h : u*e = a*d := by
    calc
      _ = u*(d-a*d) := by rw [show d-a*d = e from (eq_sub_iff_add_eq.mpr hd.symm).symm]
      _ = (u-u*a)*d := by noncomm_ring
      _ = a*d := by rw [show u-u*a = a from (eq_sub_iff_add_eq.mpr hu.symm).symm]
  exact hd.trans (by rw [h])

theorem cost {d e c a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hd : d ≤ (1+t*a)*e) (he : e ≤ (1+t)*c) :
    d ≤ (1+t*a)*(1+t)*c := by
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem slow {x : ℝ} (hx : |x| ≤ 1/2) :
    |x|^3 ≤ (4/3:ℝ)^3 * |x-x^3|^3 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 3
  have h : 3/4 ≤ |1-x^2| := by
    nlinarith [sq_abs x, le_abs_self (1-x^2), abs_nonneg x]
  rw [show x-x^3 = x*(1-x^2) by ring, abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg x)]

end BOC.ArcTransport
#print axioms BOC.ArcTransport.runs
#print axioms BOC.ArcTransport.inverse
#print axioms BOC.ArcTransport.cost
#print axioms BOC.ArcTransport.slow
