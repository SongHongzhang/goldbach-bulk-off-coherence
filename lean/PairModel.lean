import Mathlib

namespace BOC

/-- Weight at the first site when it receives the mass. -/
def win (u v ε : ℝ) : ℝ := u + (1 - ε) * v

/-- The second site retains a positive fraction of its original weight. -/
def keep (v ε : ℝ) : ℝ := ε * v

theorem pair (u v ε : ℝ) (hu : 0 < u) (hv : 0 < v)
    (he : 0 < ε) (he' : ε ≤ 1) :
    0 < win u v ε ∧ 0 < keep v ε ∧
    win u v ε + keep v ε = u + v ∧
    win u v ε * keep v ε ≤ ε * (u + v)^2 ∧
    u / (u + v) * win u v ε + v / (u + v) * keep u ε = u ∧
    u / (u + v) * keep v ε + v / (u + v) * win v u ε = v := by
  have hw : 0 < win u v ε := by
    unfold win
    have : 0 ≤ 1 - ε := sub_nonneg.mpr he'
    positivity
  have hk : 0 < keep v ε := mul_pos he hv
  have hs : win u v ε + keep v ε = u + v := by unfold win keep; ring
  refine ⟨hw, hk, hs, ?_, ?_, ?_⟩
  · calc
      _ ≤ (u + v) * (ε * (u + v)) := by
        apply mul_le_mul (by linarith) _ hk.le (by positivity)
        unfold keep
        exact mul_le_mul_of_nonneg_left (by linarith) he.le
      _ = _ := by ring
  · unfold win keep
    field_simp
    ring
  · unfold win keep
    field_simp
    ring

theorem model_failure (n R A M B J err : ℝ) (hn : 0 < n)
    (hr : R ≤ n/100) (ha : 0 ≤ A) (hm : n/3 - n/100 ≤ M-B)
    (he : -n/100 ≤ err) (hi : J = R-A-(M-B)-err) :
    J < -n/4 ∧ J < -n/1152 := by
  constructor <;> linarith

end BOC

#print axioms BOC.pair
#print axioms BOC.model_failure
