import Mathlib

namespace BOC.BitSparse

theorem shear {ι κ : Type*} [Fintype ι]
    (X Y : Matrix ι κ ℤ) (A : Matrix ι ι ℤ) :
    X + A*Y - (2:ℤ) • A * Y = X - A*Y := by
  rw [Matrix.smul_mul, two_smul ℤ]
  abel

theorem undo {ι κ : Type*} [Fintype ι]
    (X Y : Matrix ι κ ℤ) (A : Matrix ι ι ℤ) :
    X - A*Y + (2:ℤ) • A * Y = X + A*Y := by
  rw [Matrix.smul_mul, two_smul ℤ]
  abel

theorem gap {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, (x i+y i)^2) - (∑ i ∈ s, (x i-y i)^2) =
    4 * ∑ i ∈ s, x i*y i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rounding {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (e : ℝ)
    (h : ∀ i ∈ s, |x i-y i| ≤ e) :
    |(∑ i ∈ s, x i)-(∑ i ∈ s, y i)| ≤ s.card * e := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum h

theorem bound {a b c d t : ℝ} (h : |a-b| ≤ c) (k : |b-d| ≤ t) :
    |a-d| ≤ c+t := (abs_sub_le a b d).trans (add_le_add h k)

theorem conjugateRoots (x : ℂ) (hx : ‖x‖ = 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, x^i‖ * ‖x-1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  have h := norm_sub_le (x^n) (1:ℂ)
  norm_num [norm_pow, hx] at h
  exact h

theorem direction {x y t : ℝ} (ht : 0 < t) : 0 ≤ (x-y)/t ↔ y ≤ x := by
  rw [le_div_iff₀ ht,zero_mul,sub_nonneg]

#print axioms shear
#print axioms undo
#print axioms gap
#print axioms rounding
#print axioms bound
#print axioms conjugateRoots
#print axioms direction
end BOC.BitSparse
