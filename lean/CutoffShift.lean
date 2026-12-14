import Mathlib

open MeasureTheory Real

namespace BOC.CutoffShift

/-- Averaging an approximately affine function at signed weights only needs
their total mass and first moment, plus a second absolute moment for the error. -/
theorem signedShift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (w v : Ω → ℝ) (U : ℝ → ℝ) (D B m ε : ℝ)
    (hw : Integrable w μ)
    (hv : Integrable (fun x => w x * v x) μ)
    (hU : Integrable (fun x => w x * U (v x)) μ)
    (hm : Integrable (fun x => |w x| * (1 + |v x|)^2) μ)
    (h0 : ∫ x, w x ∂μ = B)
    (h1 : ∫ x, w x * v x ∂μ = B*m)
    (ha : ∀ z, |U z - (U 0 + D*z)| ≤ ε * (1 + |z|)^2) :
    |(∫ x, w x * U (v x) ∂μ) - B * U m| ≤
      ε * ((∫ x, |w x| * (1 + |v x|)^2 ∂μ) + |B| * (1 + |m|)^2) := by
  let f := fun x => w x * U 0 + D * (w x * v x)
  have hf : Integrable f μ := (hw.mul_const (U 0)).add (hv.const_mul D)
  have he : (∫ x, f x ∂μ) = B * (U 0 + D*m) := by
    dsimp [f]
    rw [integral_add (hw.mul_const (U 0)) (hv.const_mul D), integral_mul_const,
      integral_const_mul, h0, h1]
    ring
  have hl : |(∫ x, w x * U (v x) ∂μ) - B * (U 0 + D*m)| ≤
      ε * (∫ x, |w x| * (1 + |v x|)^2 ∂μ) := by
    rw [← he, ← integral_sub hU hf, ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hU.sub hf).norm (hm.const_mul ε) ?_)
    intro x
    change ‖w x * U (v x) - f x‖ ≤ ε * (|w x| * (1 + |v x|)^2)
    rw [show w x * U (v x) - f x = w x * (U (v x) - (U 0 + D*v x)) by
      dsimp [f]; ring, Real.norm_eq_abs, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha (v x)) (abs_nonneg _)
  have hr : |B * (U 0 + D*m) - B * U m| ≤ ε * (|B| * (1 + |m|)^2) := by
    rw [← mul_sub, abs_mul, abs_sub_comm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha m) (abs_nonneg _)
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add hl hr)

/-- The constant contributed by one omitted prime to the signed mean. -/
theorem localMean (p : ℝ) (hp : 2 < p) :
    (-(1 / (p-1)^2) * log p) / (1 - 1 / (p-1)^2) =
      -(log p / (p*(p-2))) := by
  have h : 0 < 1 - 1 / (p-1)^2 := by
    have ha : 1 < (p-1)^2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr ha)
  have ha : 0 < p-1 := by linarith
  have hb : 0 < p := by linarith
  have hc : 0 < p-2 := by linarith
  rw [div_eq_iff h.ne']
  field_simp
  ring

end BOC.CutoffShift

#print axioms BOC.CutoffShift.signedShift
#print axioms BOC.CutoffShift.localMean
