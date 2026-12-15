import Mathlib

namespace BOC.DualSupport

open Finset

variable {I R : Type*} [Fintype I] [Fintype R]

theorem adjoint (A : R → I → ℝ) (a : I → ℝ) (z : R → ℝ) :
    (∑ r, z r * (∑ i, A r i * a i)) =
      ∑ i, a i * (∑ r, z r * A r i) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => by ring

theorem box (x a c σ : ℝ) (hs : |σ| = 1) (ha : |a| ≤ c) :
    σ*a*x ≤ c*|x| := by
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_mul, hs, one_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

theorem gap (A : R → I → ℝ) (a b : I → ℝ) (z : R → ℝ) (σ t : ℝ) :
    (σ * (∑ r, z r) - σ*t +
       ∑ i, σ*a i*((∑ r, z r * A r i)-b i)) - (-σ*(t+∑ i, a i*b i)) =
    ∑ r, z r * (σ*(1+∑ i, A r i*a i)) := by
  have h : (∑ i, σ*a i*((∑ r, z r * A r i)-b i)) =
      σ*((∑ r, z r*(∑ i, A r i*a i)) - ∑ i, a i*b i) := by
    rw [adjoint, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  calc
    _ = σ*(∑ r, z r) + σ*(∑ r, z r*(∑ i, A r i*a i)) := by ring
    _ = _ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring

theorem weak (A : R → I → ℝ) (a b c : I → ℝ) (z : R → ℝ) (σ t : ℝ)
    (hs : |σ| = 1) (ha : ∀ i, |a i| ≤ c i) (hz : ∀ r, 0 ≤ z r)
    (hf : ∀ r, 0 ≤ σ*(1+∑ i, A r i*a i)) :
    -σ*(t+∑ i, a i*b i) ≤ σ*((∑ r, z r)-t) +
      ∑ i, c i*|(∑ r, z r * A r i)-b i| := by
  have hp := sum_nonneg (s := univ) fun r _ => mul_nonneg (hz r) (hf r)
  rw [← gap A a b z σ t] at hp
  rw [mul_sub]
  exact (sub_nonneg.mp hp).trans
    (add_le_add le_rfl (sum_le_sum fun i _ => box _ _ _ _ hs (ha i)))

theorem directed (q s β r err σ : ℝ)
    (h : r-s = q-s*β+err) (hq : 0 ≤ σ*q) :
    s*(-σ*β) + σ*err ≤ σ*(r-s) := by
  rw [h]
  linarith

end BOC.DualSupport
#print axioms BOC.DualSupport.adjoint
#print axioms BOC.DualSupport.box
#print axioms BOC.DualSupport.gap
#print axioms BOC.DualSupport.weak
#print axioms BOC.DualSupport.directed
