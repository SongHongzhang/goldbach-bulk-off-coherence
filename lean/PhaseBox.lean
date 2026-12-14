import Mathlib

namespace BOC.PhaseBox

theorem localBound (p : ℕ) [Fact p.Prime] {m u v : ℚ}
    (hm : m ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) {a b : ℤ}
    {w : ℕ} (hw : m * (u/m)^a * (v/m)^b = (w : ℚ)) :
    0 ≤ padicValRat p m + a*(padicValRat p u - padicValRat p m)
        + b*(padicValRat p v - padicValRat p m) := by
  have h : 0 ≤ padicValRat p (m * (u/m)^a * (v/m)^b) := by
    rw [hw, padicValRat.of_nat]
    exact Int.natCast_nonneg _
  have h1 := zpow_ne_zero a (div_ne_zero hu hm)
  have h2 := zpow_ne_zero b (div_ne_zero hv hm)
  rw [padicValRat.mul (mul_ne_zero hm h1) h2, padicValRat.mul hm h1,
    padicValRat.zpow, padicValRat.zpow, padicValRat.div hu hm,
    padicValRat.div hv hm] at h
  exact h

theorem isolate {p r s : ℕ} [Fact p.Prime] [Fact r.Prime] [Fact s.Prime]
    {m u v : ℚ} (hm : m ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : padicValRat p m = 0 ∧ 0 < padicValRat p u ∧ padicValRat p v = 0)
    (hr : padicValRat r m = 0 ∧ padicValRat r u = 0 ∧ 0 < padicValRat r v)
    (hs : padicValRat s u = padicValRat s v ∧
      2 * padicValRat s v < padicValRat s m ∧ 0 ≤ padicValRat s v)
    {a b : ℤ} {w : ℕ} (hw : m * (u/m)^a * (v/m)^b = (w : ℚ)) :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  have h1 := localBound p hm hu hv hw
  have h2 := localBound r hm hu hv hw
  have h3 := localBound s hm hu hv hw
  simp only [hp.1, hp.2.2, sub_zero, mul_zero, zero_add, add_zero] at h1
  simp only [hr.1, hr.2.1, sub_zero, mul_zero, zero_add, add_zero] at h2
  have ha := nonneg_of_mul_nonneg_left h1 hp.2.1
  have hb := nonneg_of_mul_nonneg_left h2 hr.2.2
  rw [hs.1] at h3
  have hab : a + b < 2 := by
    by_contra! h
    have h4 : 0 < padicValRat s m - padicValRat s v := by omega
    linarith [mul_le_mul_of_nonneg_right h h4.le, hs.2.1]
  omega

theorem budget : (1/2 : ℝ) + 3*(4/25) - 1 = -1/50 ∧
    (1/2 : ℝ) + 2*(4/25) - 1 = -9/50 := by norm_num

end BOC.PhaseBox
#print axioms BOC.PhaseBox.localBound
#print axioms BOC.PhaseBox.isolate
#print axioms BOC.PhaseBox.budget
