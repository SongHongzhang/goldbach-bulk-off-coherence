import Mathlib

open Finset
open scoped ComplexConjugate
namespace BOC.DilationFrame

theorem weightedError {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) (A : ι → ι → ℂ) (hz : ∑ i ∈ s, ‖z i‖^2 = 1) :
    ‖∑ i ∈ s, ∑ j ∈ s, z i * conj (z j) * A i j‖^2 ≤
    ∑ i ∈ s, ∑ j ∈ s, ‖A i j‖^2 := by
  let S := s ×ˢ s
  let w := fun p : ι × ι => ‖z p.1‖ * ‖z p.2‖
  let b := fun p : ι × ι => ‖A p.1 p.2‖
  have he : ∑ p ∈ S, w p ^ 2 = 1 := by
    dsimp [S, w]
    rw [sum_product]
    simp_rw [mul_pow, ← mul_sum, hz, mul_one, hz]
  have hc := sum_mul_sq_le_sq_mul_sq S w b
  rw [he, one_mul] at hc
  dsimp [S, w, b] at hc
  rw [sum_product, sum_product] at hc
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hc
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  simp only [norm_mul, RCLike.norm_conj, le_refl]

theorem mask {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (z : ι → ℂ) (c : κ → ℂ) (u : κ → ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, z i * conj (z j) *
      ∑ k ∈ t, c k * u k i * conj (u k j)) =
    ∑ k ∈ t, c k * (Complex.normSq (∑ i ∈ s, z i * u k i) : ℂ) := by
  simp only [mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.mul_conj, map_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

theorem powers :
    let a : ℝ := 14/25
    let b : ℝ := 2/25
    let c : ℝ := 3/25
    let r : ℝ := 1/25
    (b + 3/8 - a ≤ -b) ∧ (2*(b-c) = -b) ∧
      (2*c+r+(1+r-b-3*a)/2 = -b) ∧
      ((a-(1-r-2*c))/2 = -b) ∧ (2*r=b) := by norm_num

end BOC.DilationFrame
#print axioms BOC.DilationFrame.weightedError
#print axioms BOC.DilationFrame.mask
#print axioms BOC.DilationFrame.powers
