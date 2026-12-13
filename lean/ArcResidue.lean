import Mathlib

open Filter Topology Finset

namespace BOC.ArcResidue

/-- Residue as a limit, including a cancelled pole when the shift is zero. -/
theorem limit {f : ℂ → ℂ} {β δ : ℂ} (h : DifferentiableAt ℂ f β)
    (hz : f β = 0) (hs : deriv f β ≠ 0) (hc : ContinuousAt f (β+δ)) :
    Tendsto (fun w => (w - β) * (f (w + δ) / f w)) (𝓝[≠] β)
      (𝓝 (f (β + δ) / deriv f β)) := by
  have h₁ : ContinuousAt (fun w => f (w + δ)) β :=
    hc.comp (f := fun w => w + δ) (continuousAt_id.add continuousAt_const)
  have h₂ : Tendsto (fun w => f (w+δ)) (𝓝[≠] β) (𝓝 (f (β+δ))) :=
    h₁.tendsto.mono_left nhdsWithin_le_nhds
  apply (h₂.div h.hasDerivAt.tendsto_slope hs).congr'
  filter_upwards with w
  rw [Pi.div_apply, slope_def_field, hz, sub_zero, div_div_eq_mul_div]
  ring

noncomputable def profile (f : ℂ → ℂ) (β H z : ℂ) :=
  dslope f β (β + z/H) / deriv f β

theorem normalized {f : ℂ → ℂ} {β : ℂ} (H : ℂ) (hs : deriv f β ≠ 0) :
    profile f β H 0 = 1 := by
  simp [profile, hs]

theorem analytic {f : ℂ → ℂ} {β H z : ℂ} (ha : AnalyticAt ℂ f (β + z/H)) :
    AnalyticAt ℂ (profile f β H) z := by
  unfold profile
  exact ((ha.dslope β).comp (f := fun x => β + x / H) (show AnalyticAt ℂ (fun x => β + x / H) z by
    fun_prop)).div_const

theorem residue {f : ℂ → ℂ} {β : ℂ} (H z : ℂ) (hz : f β = 0) :
    f (β + z/H) / deriv f β = (z/H) * profile f β H z := by
  have e := sub_smul_dslope f β (β + z/H)
  rw [add_sub_cancel_left, smul_eq_mul, hz, sub_zero] at e
  rw [← e, profile, mul_div_assoc]

/-- Relative Euler factors at odd primes of the conductor missing from n. -/
theorem missing {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ S, 2 < p i) :
    (∏ i ∈ S, p i / (p i - 1) * (1 / (p i - 1))) =
      (∏ i ∈ S, (1 - 1 / (p i - 1)^2)) * ∏ i ∈ S, 1 / (p i - 2) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h₁ : 0 < p i - 1 := by linarith [hp i hi]
  have h₂ : 0 < p i - 2 := by linarith [hp i hi]
  field_simp
  ring

end BOC.ArcResidue

#print axioms BOC.ArcResidue.limit
#print axioms BOC.ArcResidue.normalized
#print axioms BOC.ArcResidue.analytic
#print axioms BOC.ArcResidue.residue
#print axioms BOC.ArcResidue.missing
