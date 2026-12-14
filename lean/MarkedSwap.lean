import Mathlib

open Finset
namespace BOC.MarkedSwap

theorem prune {a b f c u : ℝ} (hu : 0 ≤ u)
    (h : (1+u)*f+c < a+u*b) (hd : c ≤ a-b) : f+c < a := by
  by_contra! hn
  nlinarith [mul_nonneg hu (show 0 ≤ f-b by linarith)]

theorem boundary {ι κ : Type*} (R : Finset ι) (P : Finset κ)
    (w g : ι → ℝ) (v : κ → ℝ) (K : ι → κ → ℝ) (L M : ℝ)
    (hw : ∀ r ∈ R, 0 ≤ w r) (hl : 0 ≤ L)
    (hrow : ∀ r ∈ R, ∑ p ∈ P, v p * K r p ≤ L * g r)
    (hm : ∑ r ∈ R, w r * g r ≤ M) :
    ∑ p ∈ P, v p * ∑ r ∈ R, w r * K r p ≤ L * M := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hl)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro r hr
  have hh := mul_le_mul_of_nonneg_left (hrow r hr) (hw r hr)
  rw [Finset.mul_sum] at hh
  simpa only [mul_left_comm (w r)] using hh

theorem transport {ι : Type*} (s : Finset ι) (w a b e : ι → ℝ)
    {M δ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, a i ≤ b i + e i)
    (he : ∑ i ∈ s, w i * e i ≤ δ)
    (ha : M + δ < ∑ i ∈ s, w i * a i) :
    M < ∑ i ∈ s, w i * b i := by
  have h₁ := sum_le_sum (s := s) fun i hi =>
    mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  simp_rw [mul_add, sum_add_distrib] at h₁
  linarith

end BOC.MarkedSwap
#print axioms BOC.MarkedSwap.prune
#print axioms BOC.MarkedSwap.boundary
#print axioms BOC.MarkedSwap.transport
