import Mathlib

namespace BOC.WindowTest
open MeasureTheory

theorem detect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {f : Ω → ℝ} (hf : Integrable f μ) {D : ℝ}
    (h : ∀ x, f x ≤ 1) (hneg : ∀ x ∈ s, f x ≤ -D)
    (hm : 1 < μ.real s * (1 + D)) : ∫ x, f x ∂μ < 0 := by
  have hi := (integrable_const (μ := μ) (1 + D)).indicator hs
  have hz : (∫ x, f x ∂μ) ≤ ∫ x, (1 - s.indicator (fun _ => 1 + D) x) ∂μ := by
    apply integral_mono hf ((integrable_const _).sub hi)
    intro x
    change f x ≤ 1 - s.indicator (fun _ => 1 + D) x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      linarith [hneg x hx]
    · rw [Set.indicator_of_notMem hx, sub_zero]
      exact h x
  rw [integral_sub (integrable_const _) hi, integral_indicator hs,
    setIntegral_const, smul_eq_mul, integral_const, probReal_univ, one_smul] at hz
  linarith

end BOC.WindowTest
#print axioms BOC.WindowTest.detect
