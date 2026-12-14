import Mathlib

namespace BOC.PrefixCost

theorem step {W N L c u : ℝ} (hw : 0 < W) (hu : 0 < u) :
    (c + (N + u * (N + L))) / ((1 + u) * W) - (c + N) / W =
      u * (L - c) / ((1 + u) * W) := by
  have hp : 0 < 1 + u := by positivity
  field_simp
  ring

theorem compare {W V N M c δ : ℝ} (hw : 0 < W) (hv : 0 < V)
    (hc : 0 ≤ c) (hV : W ≤ (1+δ)*V)
    (hN : M / V ≤ N / W + δ) :
    (c + M) / V ≤ (c + N) / W + δ * (1 + c / W) := by
  have h : c / V ≤ (1+δ)*(c/W) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hv hw]
    nlinarith [mul_le_mul_of_nonneg_left hV hc]
  rw [add_div, add_div c N]
  linarith

theorem transfer {a τ C N W δ : ℝ} (hw : 0 < W) (hN : 0 ≤ N)
    (hc : 0 < C) (hd : 0 ≤ δ) (ht : τ ≤ (C+N)/W)
    (ha : (1+δ)*((C+N)/W) < a) :
    C + δ*(C+N) < a*W ∧ τ < a := by
  rw [← mul_div_assoc, div_lt_iff₀ hw] at ha
  constructor
  · nlinarith
  · refine lt_of_le_of_lt ht ((div_lt_iff₀ hw).mpr ?_)
    nlinarith [mul_nonneg hd (show 0 ≤ C+N by linarith)]

end BOC.PrefixCost
#print axioms BOC.PrefixCost.step
#print axioms BOC.PrefixCost.compare
#print axioms BOC.PrefixCost.transfer
