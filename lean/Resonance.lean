import Mathlib

noncomputable section
namespace BOC.Resonance
open Finset Real

/-- The normalized absolute coefficient of the (j+1)-st cosine. -/
def coeff (j : ℕ) : ℝ := 2 / ((2 * (j:ℝ) + 1) * (2 * (j:ℝ) + 3))

theorem mass (N : ℕ) :
    ∑ j ∈ range N, coeff j = 1 - 1 / (2 * (N:ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    unfold coeff
    push_cast
    rw [show 2 * ((N:ℝ)+1) + 1 = 2 * (N:ℝ) + 3 by ring]
    field_simp
    ring

theorem mass_sq (N : ℕ) :
    (∑ p ∈ range N ×ˢ range N, coeff p.1 * coeff p.2) ≤ 1 := by
  rw [sum_product, ← sum_mul_sum, mass]
  have h : 1 / (2 * (N:ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have h0 : 0 < 1 / (2 * (N:ℝ) + 1) := by positivity
  nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h)]

theorem tangent (x y : ℝ) : exp x * (y - x + 1) ≤ exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rwa [← exp_add, show x+(y-x)=y by ring] at h

theorem slack_jensen {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i ≤ 1) :
    exp (∑ i ∈ s, w i * v i) ≤
      (1 - ∑ i ∈ s, w i) + ∑ i ∈ s, w i * exp (v i) := by
  let x := ∑ i ∈ s, w i * v i
  have ht := mul_le_mul_of_nonneg_left (tangent x 0) (sub_nonneg.mpr hm)
  rw [exp_zero, mul_one] at ht
  have hu : (∑ i ∈ s, w i * v i) * exp x +
      (∑ i ∈ s, w i) * (exp x * (1 - x)) ≤ ∑ i ∈ s, w i * exp (v i) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    convert mul_le_mul_of_nonneg_left (tangent x (v i)) (hw i hi) using 1
    ring
  change x * exp x + _ ≤ _ at hu
  change exp x ≤ _
  linarith only [ht, hu]

theorem rational_peaks (N : ℕ) (A : ℝ) (r : ℕ × ℕ → ℝ)
    (hr : ∀ p, 0 < r p) :
    exp (A * ∑ p ∈ range N ×ˢ range N, coeff p.1 * coeff p.2 * log (r p)) ≤
      1 + ∑ p ∈ range N ×ˢ range N, coeff p.1 * coeff p.2 * r p ^ A := by
  let w := fun p : ℕ × ℕ => coeff p.1 * coeff p.2
  have hw (p : ℕ × ℕ) : 0 ≤ w p := by unfold w coeff; positivity
  have h := slack_jensen (range N ×ˢ range N) w (fun p => log (r p) * A)
    (fun p _ => hw p) (mass_sq N)
  simp_rw [← Real.rpow_def_of_pos (hr _), ← mul_assoc, ← sum_mul] at h
  rw [mul_comm A]
  exact h.trans (add_le_add_left (sub_le_self _ (sum_nonneg fun p _ => hw p)) _)

theorem cos_pair (t s : ℝ) :
    2 * cos t * cos s = cos (t-s) + cos (t+s) := by
  rw [cos_sub, cos_add]
  ring

theorem exponents :
    1 < (6/5 : ℝ) ∧ 8 * (6/5 : ℝ) / π^2 < 1 ∧
    16 * (6/5 : ℝ) / π^2 + 1/25 < 2 := by
  have hp : 9.8 < π ^ 2 := by nlinarith [Real.pi_gt_d2]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    linarith

end BOC.Resonance
#print axioms BOC.Resonance.mass
#print axioms BOC.Resonance.mass_sq
#print axioms BOC.Resonance.tangent
#print axioms BOC.Resonance.slack_jensen
#print axioms BOC.Resonance.rational_peaks
#print axioms BOC.Resonance.cos_pair
#print axioms BOC.Resonance.exponents
