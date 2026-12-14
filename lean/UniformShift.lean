import Mathlib

namespace BOC.UniformShift
open Finset

theorem translate {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * (a i + b i)^2 ≤
      2 * (∑ i ∈ s, w i * (a i)^2) + 2 * (∑ i ∈ s, w i * (b i)^2) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  nlinarith [mul_nonneg (hw i hi) (sq_nonneg (a i - b i))]

theorem smooth {ι : Type*} (s : Finset ι) (w : ι → ℝ) {m r : ℝ}
    (hm : 0 < m) (h : ∑ i ∈ s, w i = m) :
    (∑ i ∈ s, (r/m)^2*w i) = r^2/m := by
  rw [← mul_sum, h]
  field_simp

theorem column {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hb : ∀ i ∈ s, f i ≤ 1) :
    (∑ i ∈ s, w i * f i)^2 ≤ ∑ i ∈ s, w i * f i := by
  have ha := sum_nonneg (s := s) fun i hi => mul_nonneg (hw i hi) (hf i hi)
  have hc : ∑ i ∈ s, w i * f i ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ s, w i := sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi) (hb i hi)
      _ = _ := h
  nlinarith

theorem difference {x y a b c e g : ℝ} (h : |x-a| ≤ e)
    (k : |y-b| ≤ e) (l : |a-b-c| ≤ g) : |x-y-c| ≤ 2*e+g := by
  rw [abs_le] at h k l ⊢
  constructor <;> linarith

theorem rate {S t : ℝ} (hS : 1 ≤ S) (ht : 1 ≤ t) :
    1/t ≤ Real.sqrt (S/t) := by
  have tp : 0 < t := by linarith
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

end BOC.UniformShift
#print axioms BOC.UniformShift.translate
#print axioms BOC.UniformShift.smooth
#print axioms BOC.UniformShift.column
#print axioms BOC.UniformShift.difference
#print axioms BOC.UniformShift.rate
