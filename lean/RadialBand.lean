import Mathlib

namespace BOC.RadialBand

open Finset

theorem layer {v l m : ℕ} (hp : 0 < l+m) (hr : l+m < 2*v)
    (hd : v ∣ l+m) : l+m = v := by
  obtain ⟨k,hk⟩ := hd
  by_cases h : k ≤ 1
  · interval_cases k <;> simp_all
  · have : v*2 ≤ v*k := Nat.mul_le_mul_left _ (by omega)
    omega

theorem atOne (J : ℝ) : Complex.exp (Complex.I * J * Real.log 1) = 1 := by simp

theorem jacobian (u r : ℝ) :
    |u * (-r) - r * (1-u)| = |r| := by
  rw [show u * (-r) - r * (1-u) = -r by ring, abs_neg]

theorem split (u g e : ℝ) (hu : 0 < u) (hu' : u < 1) :
    g/u + e/(1-u) = (g-(g-e)*u)/(u*(1-u)) := by
  have h : 0 < 1-u := by linarith
  field_simp
  ring

theorem direction {δ u J g e : ℝ} (hd : 0 < δ) (hu : δ ≤ u)
    (hv : u ≤ 1-δ) (hJ : 0 < J) (hb : |g-e+J| ≤ J/4)
    (hc : |g-(g-e)*u| ≤ J*δ/4) :
    J*δ/2 ≤ -g ∧ J*δ/2 ≤ e := by
  have hb' := (abs_le.mp hb).2
  have hc' := abs_le.mp hc
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hb' (show 0 ≤ u by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_right hb' (show 0 ≤ 1-u by linarith)]

theorem sinc {x : ℝ} (hx : 2 ≤ |x|) (m : ℕ) :
    |(Real.sin x / x)^m| ≤ (1/2:ℝ)^m := by
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div, div_le_iff₀ (show 0 < |x| by linarith)]
  linarith [Real.abs_sin_le_one x]

theorem price {v H r : ℝ} (hp : 0 < v)
    (h₁ : |r| ≤ Real.sqrt v * H) :
    |r/v| ≤ H / Real.sqrt v := by
  rw [abs_div, abs_of_pos hp, div_le_div_iff₀ hp (Real.sqrt_pos.2 hp)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg v)
  nlinarith [Real.sq_sqrt hp.le, congrArg (H * ·) (Real.sq_sqrt hp.le)]

end BOC.RadialBand
#print axioms BOC.RadialBand.layer
#print axioms BOC.RadialBand.atOne
#print axioms BOC.RadialBand.jacobian
#print axioms BOC.RadialBand.split
#print axioms BOC.RadialBand.direction
#print axioms BOC.RadialBand.sinc
#print axioms BOC.RadialBand.price
