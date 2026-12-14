import Mathlib

open Real
noncomputable section
namespace BOC.CanonicalSupport

/-- A one-sided finite difference at a larger cutoff bounds the local slope. -/
theorem slope {D U V S M v E : ℝ} (hv : 0 < v)
    (hlin : U + v * D ≤ V + E) (hcap : V ≤ S)
    (hsign : 0 ≤ M + U - S) :
    D ≤ (M + E) / v := by
  rw [le_div_iff₀ hv]
  nlinarith

/-- If the omitted prime changes from q to a smaller p, the change in the
singular series preserves at least half the relative improvement. -/
theorem ratio {p q w : ℝ} (hp : 3 ≤ p) (hpq : p ≤ q) (hw : 1 ≤ w) :
    1 + (w * ((q-2)/(p-2)) - 1) / 2 ≤ w * ((q-1)/(p-1)) := by
  have hp₁ : 0 < p-1 := by linarith
  have hp₂ : 0 < p-2 := by linarith
  have base : 1 + ((q-2)/(p-2) - 1) / 2 ≤ (q-1)/(p-1) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hpq)]
  linarith [mul_le_mul_of_nonneg_left base (by linarith : 0 ≤ w)]

theorem gap {p q : ℝ} (hp : 3 ≤ p) (hpq : p + 1 ≤ q) :
    1/q ≤ (q-2)/(p-2) - 1 := by
  have hq : 0 < q := by linarith
  have h : 0 < p-2 := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hpq) hq.le]

/-- M = S*a, F = S*(a-T), c = S'/S, g = a'/a-1, L = S*(T'-T). -/
theorem compare {c g M F L E : ℝ}
    (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hF : 0 ≤ F) (hFM : F ≤ M) (hE₀ : 0 ≤ E) (hE : E ≤ F)
    (hr : 1 + g/2 ≤ c * (1+g))
    (hL : L ≤ M*g/2 + E) :
    F-E ≤ c * (F + M*g - L) := by
  have hM := hF.trans hFM
  have prod := mul_nonneg hM hg
  rcases le_total 1 c with h | h
  · have h₁ : F-E ≤ F + M*g - L := by linarith
    exact h₁.trans (le_mul_of_one_le_left ((sub_nonneg.mpr hE).trans h₁) h)
  have h₁ := mul_le_mul_of_nonneg_left hr hM
  have h₂ := mul_le_mul_of_nonneg_left hFM (sub_nonneg.mpr h)
  have h₃ := mul_le_mul_of_nonneg_left hL hc
  have h₄ := mul_nonneg (sub_nonneg.mpr h) prod
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hE₀]

theorem padding {x u : ℝ} :
    exp (-x) - exp (-(x+u)) ≤ exp (-x) * u := by
  rw [neg_add, exp_add]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (exp_pos (-x)).le]

end BOC.CanonicalSupport

#print axioms BOC.CanonicalSupport.slope
#print axioms BOC.CanonicalSupport.ratio
#print axioms BOC.CanonicalSupport.gap
#print axioms BOC.CanonicalSupport.compare
#print axioms BOC.CanonicalSupport.padding
