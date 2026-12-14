import Mathlib

open Finset Real MeasureTheory
open scoped FourierTransform
noncomputable section
namespace BOC.DensityFourier

/-- Plancherel before summing over the zeros. No interval-length factor. -/
theorem block {ι : Type*} (S : Finset ι) (f : ι → Lp ℂ 2 (volume : Measure ℝ))
    (a : ι → ℂ) {M : ℝ} (hf : ∀ i ∈ S, ‖f i‖ ≤ M) :
    ‖∑ i ∈ S, a i • 𝓕 (f i)‖ ≤ M * ∑ i ∈ S, ‖a i‖ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Lp.norm_fourier_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf i hi) (norm_nonneg _)

/-- Starting at the lower edge X, a unit bin carries at most
C exp((X+j+1)/4) points with weights at most exp(-(X+j)). -/
theorem bins (N : ℕ) (w : ℕ → ℝ) {C X : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hw : ∀ j < N, w j ≤ C * exp ((X+j+1)/4) * exp (-(X+j))) :
    ∑ j ∈ range N, w j ≤
      C * exp (1/4) * exp (-X/2) / (1 - exp (-(1/2))) := by
  let r := exp (-(1/2))
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hgeom : ∑ j ∈ range N, r^j ≤ 1 / (1-r) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-r)]
    linarith [geom_sum_mul r N, pow_nonneg hr.le N]
  calc
    _ ≤ ∑ j ∈ range N, C * exp (1/4) * exp (-X/2) * r^j := by
      refine sum_le_sum fun j hj => (hw j (mem_range.mp hj)).trans ?_
      dsimp only [r]
      rw [← exp_nat_mul, mul_assoc C, mul_assoc (C * _), mul_assoc C,
        ← exp_add, ← exp_add, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ hC
      exact exp_le_exp.mpr (by linarith [show (0:ℝ) ≤ j by positivity])
    _ ≤ _ := by
      rw [← mul_sum]
      convert mul_le_mul_of_nonneg_left hgeom
        (show 0 ≤ C * exp (1/4) * exp (-X/2) by positivity) using 1
      simp [r, div_eq_mul_inv]

theorem choose (h A : ℝ) (hh : 0 < h) :
    exp (-(2*A*log h)/2) = (h ^ (-A)) := by
  rw [rpow_def_of_pos hh]
  congr 1
  ring

theorem error {h M r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hM : M ≤ 4) :
    h*r*(2*M+r) ≤ 9*h*r := by
  have e : 2*M+r ≤ 9 := by linarith
  linarith [mul_le_mul_of_nonneg_left e (mul_nonneg hh hr)]

end BOC.DensityFourier

#print axioms BOC.DensityFourier.block
#print axioms BOC.DensityFourier.bins
#print axioms BOC.DensityFourier.choose
#print axioms BOC.DensityFourier.error
