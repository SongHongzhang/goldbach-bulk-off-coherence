import Mathlib

open Finset

namespace BOC.ProgressionMean

variable {F : Type*} [Field F] [Fintype F]

/-- The local quadratic correlation for a nonzero sum. -/
theorem pair {χ : MulChar F ℝ} (hχ : χ ≠ 1) (h : χ⁻¹ = χ)
    {t : F} (ht : t ≠ 0) :
    ∑ x : F, χ x * χ (t - x) = -χ (-1) := by
  have ht' : χ t * χ t = 1 := by
    have he : χ * χ = 1 := by calc
      χ * χ = χ⁻¹ * χ := by rw [h]
      _ = 1 := inv_mul_cancel _
    rw [← MulChar.mul_apply, he, MulChar.one_apply (isUnit_iff_ne_zero.mpr ht)]
  have hJ := jacobiSum_nontrivial_inv hχ
  rw [h, jacobiSum] at hJ
  rw [← hJ]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ t ht).symm _ _ ?_
  intro x
  obtain ⟨y, rfl⟩ := (Equiv.mulLeft₀ t ht).surjective x
  rw [Equiv.symm_apply_apply]
  change χ (t*y) * χ (t - t*y) = χ y * χ (1-y)
  rw [← mul_one_sub, map_mul, map_mul, mul_mul_mul_comm, ht', one_mul]

/-- The first moment of the label among admissible local partners. -/
theorem single {χ : MulChar F ℝ} (hχ : χ ≠ 1) {t : F} (ht : t ≠ 0) :
    ∑ x : F, (1 : MulChar F ℝ) x * χ (t - x) = -χ t := by
  have hJ := jacobiSum_one_nontrivial hχ
  rw [jacobiSum] at hJ
  calc
    _ = χ t * ∑ x : F, (1 : MulChar F ℝ) x * χ (1 - x) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ t ht).symm _ _ ?_
      intro x
      obtain ⟨y, rfl⟩ := (Equiv.mulLeft₀ t ht).surjective x
      rw [Equiv.symm_apply_apply]
      change (1 : MulChar F ℝ) (t*y) * χ (t - t*y) = _
      rw [← mul_one_sub, map_mul, map_mul, MulChar.one_apply (isUnit_iff_ne_zero.mpr ht)]
      ring
    _ = _ := by rw [hJ]; ring

/-- Mixing in the omitted divisors costs only their total excess mass. -/
theorem mix {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {C y : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, f i ≤ y + C) :
    y + ∑ i ∈ s, w i * f i ≤
      (1 + ∑ i ∈ s, w i) * y + C * ∑ i ∈ s, w i := by
  have h := sum_le_sum (s := s) fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
  rw [← sum_mul] at h
  linarith

/-- Transfer of a lower bound on a progression mean to a single local expression. -/
theorem compare {A M V R B E W : ℝ} (hw : 0 ≤ W)
    (ha : B ≤ A - M + E) (hv : V = W * A)
    (hm : R ≤ W * M + E) :
    W * B - (W+1) * E ≤ V - R := by
  rw [hv]
  nlinarith [mul_le_mul_of_nonneg_left ha hw]

/-- A deficient weighted mean forces positive weight on failed inequalities. -/
theorem failures {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (B C δ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, B - C ≤ f i)
    (hm : ∑ i ∈ s, w i * f i ≤ (B - δ) * ∑ i ∈ s, w i) :
    δ * ∑ i ∈ s, w i ≤ C * ∑ i ∈ s with f i < B, w i := by
  have h : ∑ i ∈ s, w i * B - ∑ i ∈ s, w i * f i ≤
      ∑ i ∈ s, if f i < B then w i * C else 0 := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    split
    · nlinarith [mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)]
    · rename_i h
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (le_of_not_gt h) (hw i hi))
  rw [← sum_filter, ← sum_mul, ← sum_mul] at h
  linarith

end BOC.ProgressionMean

#print axioms BOC.ProgressionMean.pair
#print axioms BOC.ProgressionMean.single
#print axioms BOC.ProgressionMean.mix
#print axioms BOC.ProgressionMean.compare
#print axioms BOC.ProgressionMean.failures
