import Mathlib

noncomputable section
namespace BOC.ModSquare
open Finset

theorem bilinear {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x y : ι → ℂ) :
    ‖∑ i, x i * y (σ i)‖^2 ≤ (∑ i, ‖x i‖^2) * ∑ i, ‖y i‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun i => x i * y (σ i))) 2
  simp only [norm_mul] at h
  refine h.trans ?_
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y (σ i)‖)
  rwa [Equiv.sum_comp σ (fun i => ‖y i‖^2)] at hc

theorem perturb {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x y : ι → ℂ) :
    ‖(∑ i, x i * x (σ i)) - ∑ i, y i * y (σ i)‖^2 ≤
    2 * (∑ i, ‖x i - y i‖^2) * ((∑ i, ‖x i‖^2) + ∑ i, ‖y i‖^2) := by
  have h : (∑ i, x i * x (σ i)) - ∑ i, y i * y (σ i) =
      (∑ i, (x i-y i) * x (σ i)) + ∑ i, y i * (x (σ i)-y (σ i)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have h1 := bilinear σ (fun i => x i - y i) x
  have h2 := bilinear σ y (fun i => x i - y i)
  nlinarith [sq_nonneg (‖∑ i, (x i-y i) * x (σ i)‖ -
    ‖∑ i, y i * (x (σ i)-y (σ i))‖)]

theorem merge {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → κ → ℂ) :
    (∑ i, ‖∑ j, x i j‖^2) ≤ (Fintype.card κ : ℝ) * ∑ i, ∑ j, ‖x i j‖^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ (x i)) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : κ => (1:ℝ)) (fun j => ‖x i j‖)

theorem core {q r Q d : ℝ} (hq : 0 < q) (hr : 0 < r)
    (h : q ≤ Q) (h' : r ≤ Q) (hd : 1 ≤ q*r*d) :
    1/(3*q*Q) + 1/(3*r*Q) < d := by
  have hQ := hq.trans_le h
  have h1 : q+r < 3*Q := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd hQ.le]

theorem phase (b a W q v : ℤ) (h : b*q + a*W = 1) :
    b*q*v - v = -(a*W*v) := by
  linear_combination v*h

theorem count {ι : Type*} (A : Finset ι) (f : ι → ℝ) (t : ℝ) (hp : 0 ≤ t)
    (ht : ∀ i ∈ A, t ≤ |f i|) :
    A.card * t^2 ≤ ∑ i ∈ A, f i ^ 2 := by
  have hn := fun i (hi : i ∈ A) => ht i hi
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => by simpa using pow_le_pow_left₀ hp (hn i hi) 2

end BOC.ModSquare
#print axioms BOC.ModSquare.bilinear
#print axioms BOC.ModSquare.perturb
#print axioms BOC.ModSquare.merge
#print axioms BOC.ModSquare.core
#print axioms BOC.ModSquare.phase
#print axioms BOC.ModSquare.count
