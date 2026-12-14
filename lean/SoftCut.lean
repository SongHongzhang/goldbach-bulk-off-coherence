import Mathlib

namespace BOC.SoftCut

open Complex Finset

theorem realCos (a b : ℝ) :
    (cos ((a : ℂ) + b * I)).re = Real.cos a * Real.cosh b := by
  rw [cos_add, cos_mul_I, sin_mul_I, ← ofReal_cos, ← ofReal_cosh,
    ← ofReal_sin, ← ofReal_sinh]
  simp only [mul_re, mul_im, sub_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

theorem strip {a : ℝ} (ha : |a| ≤ 1/2) (b : ℝ) :
    Real.exp |b| / 4 ≤ (cos ((a : ℂ) + b * I)).re := by
  rw [realCos]
  have h₁ : 1/2 ≤ Real.cos a := by
    have h : 1-a^2/2 ≤ Real.cos a := Real.one_sub_sq_div_two_le_cos
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    nlinarith
  have h₂ : Real.exp |b| / 2 ≤ Real.cosh b := by
    rw [Real.cosh_eq]
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos (-b)]
    · rw [abs_of_nonpos h]
      linarith [Real.exp_pos b]
  nlinarith [mul_le_mul h₁ h₂ (by positivity) (by linarith)]

theorem taper {a e : ℝ} (ha : |a| ≤ 1/2) (he : 0 ≤ e) (b : ℝ) :
    ‖exp ((e : ℂ) * (1-cos ((a : ℂ) + b * I)))‖ ≤
    Real.exp (e*(1-Real.exp |b|/4)) := by
  rw [norm_exp, Real.exp_le_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    sub_re, one_re]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (strip ha b) 1) he

theorem far {e H y : ℝ} (hs : e ≤ 1)
    (h : 4*(1+H^2) ≤ e*y) : Real.exp (e*(1-y/4)) ≤ Real.exp (-(H^2)) := by
  rw [Real.exp_le_exp]
  nlinarith

theorem weight {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (g : ι → ℝ) (hp : ∀ i ∈ s, 1 ≤ p i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hle : ∀ i ∈ s, g i ≤ p i) :
    |∏ i ∈ s, (1-g i)| ≤ ∏ i ∈ s, p i := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro i hi
  rw [abs_le]
  constructor <;> linarith [hp i hi, hg i hi, hle i hi]

theorem leakage {x y k : ℝ} (hk : k ≤ x+y) : k/2 ≤ x ∨ k/2 ≤ y := by
  by_cases h : k/2 ≤ x
  · exact Or.inl h
  right
  linarith

theorem transfer {a b c d M E : ℝ} (h₁ : |a-c| ≤ E)
    (h₂ : |b-d| ≤ E) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |a*b-c*d| ≤ E*M + M*E := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h₁ hb (abs_nonneg _) ((abs_nonneg _).trans h₁))
    (mul_le_mul hc h₂ (abs_nonneg _) ((abs_nonneg _).trans hc))

end BOC.SoftCut
#print axioms BOC.SoftCut.realCos
#print axioms BOC.SoftCut.strip
#print axioms BOC.SoftCut.taper
#print axioms BOC.SoftCut.far
#print axioms BOC.SoftCut.weight
#print axioms BOC.SoftCut.leakage
#print axioms BOC.SoftCut.transfer
