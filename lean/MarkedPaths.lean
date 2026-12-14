import Mathlib

namespace BOC.MarkedPaths
open Finset

theorem cubic {R : Type*} [Ring R] (C E : R) (hc : C^3 = C) :
    (C+E) - (C+E)^3 =
    E - (C^2*E + C*E*C + E*C^2) - (C*E^2 + E*C*E + E^2*C) - E^3 := by
  calc
    _ = C - C^3 + E - (C^2*E + C*E*C + E*C^2) -
        (C*E^2 + E*C*E + E^2*C) - E^3 := by noncomm_ring
    _ = _ := by rw [hc, sub_self, zero_add]

theorem cut {R : Type*} [Ring R] (U C V : R) (hc : C^3 = C) :
    U*C*V = (U*C)*C*(C*V) := by
  calc
    _ = U*C^3*V := by rw [hc]
    _ = _ := by noncomm_ring

theorem row {ι : Type*} (s : Finset ι) (a f : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * f i)^2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * f i^2) := by
  have hs : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (f i - f j)^2 := by
    exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (sq_nonneg _)
  have h (i j : ι) : a i * a j * (f i - f j)^2 =
      a i * f i^2 * a j + a i * (a j * f j^2) -
      2 * (a i * f i * (a j * f j)) := by ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at hs
  nlinarith only [hs]

theorem doubleStep {x d : ℝ} {a b : ℤ} (hd : 3*d < 1)
    (ha : |x-a| ≤ d) (hb : |2*x-b| ≤ d) : b = 2*a := by
  rw [abs_le] at ha hb
  have h₁ : (b:ℝ) - 2*a < 1 := by linarith
  have h₂ : 2*(a:ℝ) - b < 1 := by linarith
  have g₁ : b - 2*a < 1 := by exact_mod_cast h₁
  have g₂ : 2*a - b < 1 := by exact_mod_cast h₂
  omega

theorem mass {ι : Type*} (s : Finset ι) (g e : ι → ℝ)
    {v M : ℝ} (hv : 0 ≤ v) (h : ∀ i ∈ s, g i * v ≤ e i)
    (ht : ∑ i ∈ s, e i ≤ M) {G : ℝ} (hg : 0 < G) (hb : G ≤ ∑ i ∈ s, g i) :
    v ≤ M/G := by
  rw [le_div_iff₀ hg, mul_comm]
  refine (mul_le_mul_of_nonneg_right hb hv).trans ?_
  rw [sum_mul]
  exact (sum_le_sum h).trans ht

end BOC.MarkedPaths
#print axioms BOC.MarkedPaths.cubic
#print axioms BOC.MarkedPaths.cut
#print axioms BOC.MarkedPaths.row
#print axioms BOC.MarkedPaths.doubleStep
#print axioms BOC.MarkedPaths.mass
