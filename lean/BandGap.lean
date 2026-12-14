import Mathlib

namespace BOC.BandGap

open Finset

theorem head {R : Type*} [CommRing R] (x : R) (r m : ℕ) (hr : r ≤ m+1) :
    x^r ∣ 1 - ∑ k ∈ range r, x^k * (1-x)^(m-k) * (m.choose k : R) := by
  have h := add_pow x (1-x) m
  rw [show x + (1-x) = 1 by ring, one_pow] at h
  have ht := sum_range_add_sum_Ico (fun k => x^k * (1-x)^(m-k) * (m.choose k : R)) hr
  rw [← h] at ht
  nth_rw 1 [← ht]
  rw [add_sub_cancel_left]
  refine dvd_sum fun i hi => ?_
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (pow_dvd_pow x (mem_Ico.mp hi).1) _) _

theorem arc {x : ℝ} (h : |x| ≤ 1/4) : |1 - 32*x^2| ≤ 1 := by
  have hx := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at hx
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x]

theorem cheb {p : ℝ} (hp : 1/2 ≤ p) (h : p ≤ 1) :
    p^3 + (p^3)⁻¹ ≤ 2 * (1 + 32*(p+p⁻¹-2)) := by
  have hp' : 0 < p := by linarith
  have h₁ : (1+p+p^2)^2 ≤ (8*p)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (1-p)) (sub_nonneg.mpr h₁)]

theorem normStep {n : ℕ} {x z : ℂ} (hx : ‖x‖ = 1)
    (hz : ‖z‖ ≤ 1) : ‖x^n*z‖ ≤ 1 := by
  rw [norm_mul, norm_pow, hx, one_pow, one_mul]
  exact hz

theorem interpolate {R : Type*} [Field R] (r : ℕ) (p t b d : R)
    (hp : p ≠ 0) (hd : d ≠ 0) :
    b + (t-b)*(p/p)^r*d/d = t := by
  rw [div_self hp, one_pow, mul_one, mul_div_cancel_right₀ _ hd]
  ring

theorem gap {x y : ℝ} (hy : y > 0) (hx : x ≤ 1/2)
    (k : ℕ) (hk : 1 ≤ k) (hx' : 0 ≤ x) : y * x^k ≤ y/2 := by
  have hs := pow_le_pow_of_le_one hx' (by linarith : x ≤ 1) hk
  rw [pow_one] at hs
  nlinarith

theorem cost {w a m t : ℝ} (hw : 0 < w) (h : t ≤ -(1-w)*a+w*m) :
    (t+(1-w)*a)/w ≤ m := by
  rw [div_le_iff₀ hw]
  linarith

end BOC.BandGap
#print axioms BOC.BandGap.head
#print axioms BOC.BandGap.arc
#print axioms BOC.BandGap.cheb
#print axioms BOC.BandGap.normStep
#print axioms BOC.BandGap.interpolate
#print axioms BOC.BandGap.gap
#print axioms BOC.BandGap.cost
