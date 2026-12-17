import Mathlib

namespace BOC.HeightHoneyeater

theorem threshold (a : ℝ) (h : 0 < a) :
    2*a*Real.log (Real.exp (1/(2*a)))=1 := by
  rw [Real.log_exp]; field_simp

theorem integrated (a c : ℝ) (hc : 2*a*Real.log c=1) :
    1+(c-1)-2*a*(∫ s in (1:ℝ)..c, Real.log s) = 2*a*(c-1) := by
  rw [integral_log, Real.log_one]
  linear_combination -c * hc

theorem average (a c : ℝ) (hc : 2*a*Real.log c=1) :
    (c-1)/Real.log c = 2*a*(c-1) := by
  have h : Real.log c ≠ 0 := by intro h; rw [h, mul_zero] at hc; norm_num at hc
  rw [div_eq_iff h]
  linear_combination -(c-1)*hc

theorem margin (a c : ℝ) (ha : 0 < a) (hc : Real.exp (1/(2*a)) < c) :
    1 < 2*a*Real.log c := by
  have h := Real.log_lt_log (Real.exp_pos _) hc
  rw [Real.log_exp] at h
  rw [div_lt_iff₀ (by positivity : 0 < 2*a)] at h
  linarith

theorem stepCost (x y : ℝ) (h : 1 ≤ x) (k : x ≤ y) (g : y ≤ 3/2) :
    0 ≤ y-x ∧ y-x ≤ 1/2 := by constructor <;> linarith

theorem bias (a b y e : ℝ) (h₁ : |a-y| ≤ e) (h₂ : |b-y| ≤ e) :
    |a-b| ≤ 2*e := by
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem factor (m d t : ℝ) (hd : d ≠ 0) :
    (m/d-1)*d*t = (m-d)*t := by field_simp

#print axioms threshold
#print axioms integrated
#print axioms average
#print axioms margin
#print axioms stepCost
#print axioms bias
#print axioms factor

end BOC.HeightHoneyeater
