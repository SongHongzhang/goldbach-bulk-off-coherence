import Mathlib

open Finset
namespace BOC.TailWindow

theorem marked {ι κ : Type*} (D : Finset ι) (P : Finset κ)
    (w : ι → ℝ) (b : κ → ℝ) (a : ι → κ → ℝ) (L I : ℝ)
    (hmark : ∀ d ∈ D, L * w d ≤ ∑ p ∈ P, a d p)
    (hcol : ∀ p ∈ P, ∑ d ∈ D, a d p ≤ b p * (I + ∑ d ∈ D, w d)) :
    (L - ∑ p ∈ P, b p) * ∑ d ∈ D, w d ≤ (∑ p ∈ P, b p) * I := by
  have h := sum_le_sum hmark
  rw [← mul_sum, sum_comm] at h
  have h' := h.trans (sum_le_sum hcol)
  rw [← sum_mul] at h'
  linarith

theorem rare {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c y : ℝ)
    (hy : 0 < y) (h : ∀ i ∈ S, c * y ≤ f i)
    (hu : ∑ i ∈ S, f i ≤ y) : (S.card : ℝ) * c ≤ 1 := by
  have hs := (sum_le_sum h).trans hu
  rw [sum_const, nsmul_eq_mul, ← mul_assoc] at hs
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hs : _ ≤ 1 * y) hy

end BOC.TailWindow
#print axioms BOC.TailWindow.marked
#print axioms BOC.TailWindow.rare
