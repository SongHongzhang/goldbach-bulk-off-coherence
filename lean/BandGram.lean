import Mathlib

namespace BOC.BandGram
open Complex
open scoped ComplexConjugate

theorem gram {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (u : κ → ι → ℂ) (z : κ → ℂ)
    (hw : ∀ v ∈ I, 0 ≤ w v) :
    0 ≤ (∑ j ∈ J, ∑ k ∈ J, z j * conj (z k) *
      ∑ v ∈ I, (w v : ℂ) * u j v * conj (u k v)).re := by
  simp only [Finset.mul_sum]
  conv_rhs =>
    arg 1
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, re_sum]
  refine Finset.sum_nonneg fun v hv => ?_
  have he : (∑ j ∈ J, ∑ k ∈ J, z j * conj (z k) *
      (↑(w v) * u j v * conj (u k v))) =
      ↑(w v) * ↑(normSq (∑ j ∈ J, z j * u j v)) := by
    rw [← mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]
    ring
  rw [he, ← ofReal_mul, ofReal_re]
  exact mul_nonneg (hw v hv) (normSq_nonneg _)

theorem bound {ι : Type*} (I : Finset ι) (w : ι → ℝ) (u : ι → ℂ)
    (hw : ∀ v ∈ I, 0 ≤ w v) (hu : ∀ v ∈ I, ‖u v‖ = 1) :
    ‖∑ v ∈ I, (w v : ℂ) * u v‖ ≤ ∑ v ∈ I, w v := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun v hv => ?_))
  rw [norm_mul, hu v hv, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (hw v hv)]

end BOC.BandGram
#print axioms BOC.BandGram.gram
#print axioms BOC.BandGram.bound
