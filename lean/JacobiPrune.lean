import Mathlib

open Finset
namespace BOC.JacobiPrune

theorem reflect {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (f : ι → ι) (a b : ι → ℂ) (hs : s ⊆ t)
    (hf : Set.InjOn f ↑s) (ht : s.image f ⊆ t) :
    ‖∑ i ∈ s, a i * b (f i)‖^2 ≤
      (∑ i ∈ t, ‖a i‖^2) * ∑ i ∈ t, ‖b i‖^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b (f i)‖)).trans ?_
  have he := sum_le_sum_of_subset_of_nonneg (f := fun i => ‖b i‖^2)
    ht (fun _ _ _ => sq_nonneg _)
  rw [sum_image hf] at he
  exact mul_le_mul (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _) he
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem aggregate {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a b : ι → ℝ)
    (z : ι → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ a i * b i) :
    ‖∑ i ∈ s, (w i : ℂ) * z i‖^2 ≤
      (∑ i ∈ s, w i * a i ^ 2) * ∑ i ∈ s, w i * b i ^ 2 := by
  have h : ‖∑ i ∈ s, (w i : ℂ) * z i‖ ≤
      ∑ i ∈ s, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
    refine (mul_le_mul_of_nonneg_left (hz i hi) (hw i hi)).trans_eq ?_
    rw [mul_mul_mul_comm (Real.sqrt (w i)), ← sq, Real.sq_sqrt (hw i hi)]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2) ?_
  have hh := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * a i)
    (fun i => Real.sqrt (w i) * b i)
  have eq (c : ι → ℝ) : ∑ i ∈ s, (Real.sqrt (w i) * c i)^2 =
      ∑ i ∈ s, w i * c i ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [eq a, eq b] at hh
  exact hh

theorem sliceBound {ι : Type*} (s : Finset ι) (A : ι → ℂ) (B : ℝ)
    (h : ∀ i ∈ s, ‖A i‖ ≤ B) :
    ‖∑ i ∈ s, A i‖ ≤ (s.card : ℝ) * B := by
  simpa using (norm_sum_le s A).trans (sum_le_sum h)

theorem split {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s u : Finset ι) (t v : Finset κ) (hu : u ⊆ s) (hv : v ⊆ t)
    (F : ι → κ → ℂ) :
    (∑ i ∈ s, ∑ j ∈ t, F i j) - (∑ i ∈ s \ u, ∑ j ∈ t \ v, F i j) =
      (∑ i ∈ u, ∑ j ∈ t, F i j) + ∑ i ∈ s \ u, ∑ j ∈ v, F i j := by
  have he : (∑ i ∈ s \ u, ∑ j ∈ t \ v, F i j) + (∑ i ∈ s \ u, ∑ j ∈ v, F i j) =
      ∑ i ∈ s \ u, ∑ j ∈ t, F i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_sdiff hv
  have hs := sum_sdiff (f := fun i => ∑ j ∈ t, F i j) hu
  rw [← he] at hs
  rw [← hs]
  abel

end BOC.JacobiPrune
#print axioms BOC.JacobiPrune.reflect
#print axioms BOC.JacobiPrune.aggregate
#print axioms BOC.JacobiPrune.sliceBound
#print axioms BOC.JacobiPrune.split
