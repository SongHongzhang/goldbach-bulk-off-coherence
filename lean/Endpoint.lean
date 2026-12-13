import Mathlib

open Finset MeasureTheory

namespace BOC.Endpoint

variable {ι : Type*}

/-- The length of a slice is the linear ramp, with the lower cutoff strict. -/
theorem ramp (t b y : ℝ) :
    (if t < b then max (y - b) 0 else 0) =
    ∫ _ in Set.Ioc b y, (if t < b then (1 : ℝ) else 0) := by
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal', smul_eq_mul]
  split_ifs <;> simp

/-- A common upper threshold may be removed after taking the absolute value. -/
theorem window (s : Finset ι) (c l : ι → ℝ) (t r y : ℝ) :
    |∑ i ∈ s, (if t < l i ∧ l i ≤ t + r ∧ t + r ≤ y then c i else 0)| ≤
      |∑ i ∈ s, (if t < l i ∧ l i ≤ t + r then c i else 0)| := by
  by_cases h : t + r ≤ y
  · simp [h]
  · simp [h, abs_nonneg]

/-- A weighted first moment bounded by support and second moment on finite cells. -/
theorem cells (s : Finset ι) (v w f : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, v i * |f i|) ^ 2 ≤
      (∑ i ∈ s, v i / w i) * ∑ i ∈ s, v i * w i * f i ^ 2 := by
  let u := fun i => Real.sqrt (v i / w i)
  let b := fun i => u i * (w i * |f i|)
  have hu (i) (hi : i ∈ s) : u i ^ 2 = v i / w i :=
    Real.sq_sqrt (div_nonneg (hv i hi) (hw i hi).le)
  have he (i) (hi : i ∈ s) : u i * b i = v i * |f i| := by
    dsimp only [b]
    rw [← mul_assoc, ← sq, hu i hi, ← mul_assoc, div_mul_cancel₀ _ (hw i hi).ne']
  have hb (i) (hi : i ∈ s) : b i ^ 2 = v i * w i * f i ^ 2 := by
    dsimp only [b]
    rw [mul_pow, hu i hi, mul_pow, sq_abs]
    have hi' := (hw i hi).ne'
    field_simp
  have h := sum_mul_sq_le_sq_mul_sq s u b
  rwa [sum_congr rfl he, sum_congr rfl hu, sum_congr rfl hb] at h

/-- Squarefree Möbius expansion, with the outer sum over all subsets of primes. -/
theorem euler (s : Finset ι) (v : ι → ℝ) (z : ι → ℂ) :
    (∑ a ∈ s.powerset, (∏ i ∈ a, v i) *
      ‖∑ b ∈ a.powerset, ∏ i ∈ b, -z i‖ ^ 2) =
    ∏ i ∈ s, (1 + v i * ‖1 - z i‖ ^ 2) := by
  rw [prod_one_add s]
  apply sum_congr rfl
  intro a _
  rw [← prod_one_add a, Complex.norm_prod, ← prod_pow, ← prod_mul_distrib]
  simp only [sub_eq_add_neg]

end BOC.Endpoint

#print axioms BOC.Endpoint.ramp
#print axioms BOC.Endpoint.window
#print axioms BOC.Endpoint.cells
#print axioms BOC.Endpoint.euler
