import Mathlib

namespace BOC.CenterMoment
open Finset

theorem twoEdges {p : ℝ} (hp : 2 < p) :
    (1 + 2 * (-(1/(p-1)^2)) + (1 + (p-2)/(p-1)^2)/(p-1)) =
      (1 + 1/(p-1)) * (1 - 1/(p-1)^2) := by
  have h : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem residual {p : ℝ} (hp : 2 < p) :
    (1 + (p-2)/(p-1)^2)/(p-1) - 1/(p-1) = (p-2)/(p-1)^3 := by
  have h : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem sharp {ι : Type*} (s : Finset ι) (w b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * b i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (b i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * b i)
  simp_rw [← mul_assoc, ← sq, mul_pow] at h
  have he (f : ℝ → ι → ℝ) :
      ∑ i ∈ s, f ((Real.sqrt (w i))^2) i = ∑ i ∈ s, f (w i) i := by
    refine sum_congr rfl fun i hi => ?_
    rw [Real.sq_sqrt (hw i hi)]
  rw [he (fun a i => a * b i), he (fun a _ => a), he (fun a i => a * (b i)^2)] at h
  exact h

theorem gap {ι : Type*} (s : Finset ι) (w b : ι → ℝ) (c : ℝ) :
    c * (∑ i ∈ s, w i * b i) - (∑ i ∈ s, w i * (b i)^2) =
      ∑ i ∈ s, w i * b i * (c-b i) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end BOC.CenterMoment

#print axioms BOC.CenterMoment.twoEdges
#print axioms BOC.CenterMoment.residual
#print axioms BOC.CenterMoment.sharp
#print axioms BOC.CenterMoment.gap
