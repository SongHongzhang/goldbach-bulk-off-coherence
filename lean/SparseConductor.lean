import Mathlib

open Real
noncomputable section
namespace BOC.SparseConductor

/-- Filling a missing odd prime. The resulting tail only uses
the old tail and an interval of width log p with coefficient 1/p. -/
theorem fill {p W a b U V : ℝ} (hp : 2 ≤ p) (hV : 0 ≤ V)
    (hU : 0 ≤ U) (ha : W*a ≤ U) (hb : W*(b-a) ≤ V*p) :
    W*(p/(p-1))*((1-1/p)*a+b/p) ≤ 2*(U+V) := by
  have h : 0 < p-1 := by linarith
  have hp' : 0 < p := by linarith
  have ident : W*(p/(p-1))*((1-1/p)*a+b/p) = (p*(W*a)+W*(b-a))/(p-1) := by
    field_simp
    ring
  rw [ident, div_le_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_left ha hp'.le,
    mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hU hV)]

theorem missing {p W : ℝ} (hp : 2 < p) :
    W*(p-2)/(p-1) * (1/(p-2)) = W/(p-1) := by
  have h : 0 < p-2 := by linarith
  have h' : 0 < p-1 := by linarith
  field_simp

/-- A grid point above the benchmark forces the weighted tail to be small. -/
theorem smallTail {R S g A T u : ℝ} (hR : 0 < R) (hg : 0 < g)
    (hA : 0 ≤ A) (hS : A*R ≤ S) (hu : log (g/R) ≤ u)
    (h : T ≤ A*exp (-u)) : T ≤ S/g := by
  have he := exp_le_exp.mpr hu
  rw [exp_log (div_pos hg hR)] at he
  rw [div_le_iff₀ hR] at he
  rw [exp_neg, ← div_eq_mul_inv] at h
  exact h.trans ((div_le_div_iff₀ (exp_pos _) hg).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left he hA,
      mul_le_mul_of_nonneg_right hS (exp_pos u).le]))

/-- Compare two logarithmic thresholds with the same missing factor. -/
theorem ratio {C R g f : ℝ} (hC : 0 < C) (hR : 0 < R) (hg : 0 < g) (hf : g ≤ f) :
    max 0 (log (f/(C*R))) - max 0 (log (g/(C*R))) ≤ (f-g)/g := by
  have hf' := hg.trans_le hf
  have hh := log_le_sub_one_of_pos (div_pos hf' hg)
  rw [log_div hf'.ne' hg.ne'] at hh
  rw [log_div hf'.ne' (mul_pos hC hR).ne', log_div hg.ne' (mul_pos hC hR).ne',
      sub_div, div_self hg.ne']
  have h₀ := log_le_log hg hf
  apply sub_le_iff_le_add.mpr
  apply max_le
  · linarith [le_max_left (0:ℝ) (log g - log (C*R))]
  · linarith [le_max_right (0:ℝ) (log g - log (C*R))]

end BOC.SparseConductor

#print axioms BOC.SparseConductor.fill
#print axioms BOC.SparseConductor.missing
#print axioms BOC.SparseConductor.smallTail
#print axioms BOC.SparseConductor.ratio
