import Mathlib

namespace BOC.GramPrune
open Finset Matrix

theorem remove {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, t*w i ≤ r i) :
    t * ∑ i ∈ s, w i ≤ ∑ i ∈ s, r i := by
  rw [mul_sum]
  exact sum_le_sum h

theorem rows {ι : Type*} (s : Finset ι) (a : ι → ℝ) (R : ι → ι → ℝ)
    (hn : ∀ i j, 0 ≤ R i j) (hs : ∀ i j, R i j = R j i) :
    ∑ i ∈ s, ∑ j ∈ s, R i j * |a i * a j| ≤
    ∑ i ∈ s, (∑ j ∈ s, R i j) * (a i)^2 := by
  have p (i j : ι) : R i j * |a i * a j| ≤
      (R i j * (a i)^2 + R j i * (a j)^2) / 2 := by
    rw [hs j i, abs_mul]
    have hh := mul_nonneg (hn i j) (sq_nonneg (|a i|-|a j|))
    rw [sub_sq, sq_abs, sq_abs] at hh
    linarith
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => p i j) ?_
  simp_rw [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => R j i * (a j)^2)]
  simp_rw [← sum_mul]
  exact le_of_eq (by ring)

theorem scale (x y R ε : ℝ) (h : |x - y| ≤ ε*y) (hR : R ≤ y)
    (he : ε ≤ 1) : (1-ε)*R ≤ x := by
  have hh := (abs_le.mp h).1
  nlinarith

theorem schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix Unit Unit ℝ) (B : Matrix Unit ι ℝ) (C : Matrix ι Unit ℝ)
    (D : Matrix ι ι ℝ) [Invertible D] (hd : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det / D.det =
      (A - B * ⅟D * C) () () := by
  rw [Matrix.det_fromBlocks₂₂, mul_div_cancel_left₀ _ hd, Matrix.det_unique]

theorem compare (x y c h a b : ℝ) (he : x+a = c*y) (hf : h+b = c*y) :
    x-h = b-a := by linarith

end BOC.GramPrune
#print axioms BOC.GramPrune.remove
#print axioms BOC.GramPrune.rows
#print axioms BOC.GramPrune.scale
#print axioms BOC.GramPrune.schur
#print axioms BOC.GramPrune.compare
