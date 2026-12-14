import Mathlib

open Real

namespace BOC.ZeroWindow

/-- Test an exponential written as a positive root without evaluating the root. -/
theorem integerTest {A C y : ℝ} {u t : ℕ} (hA : 0 < A) (hy : 0 < y)
    (hu : u ≠ 0) (hpow : y^u * (2:ℝ)^t = 1) :
    C < A*y ↔ C ≤ 0 ∨ (0 < C ∧ C^u * (2:ℝ)^t < A^u) := by
  rcases le_or_gt C 0 with hc | hc
  · exact iff_of_true (hc.trans_lt (mul_pos hA hy)) (Or.inl hc)
  rw [or_iff_right (not_le.mpr hc), and_iff_right hc]
  have eq : (A*y)^u * (2:ℝ)^t = A^u := by
    rw [mul_pow, mul_assoc, hpow, mul_one]
  constructor
  · intro h
    rw [← eq]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hc.le hu) (by positivity)
  · intro h
    by_contra! bad
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hA hy).le bad u)
      (show (0:ℝ) ≤ 2^t by positivity)
    linarith

/-- Take the next grid point strictly to the right, including at ties. -/
theorem next {x Q : ℝ} (hx : 0 ≤ x) (hQ : 0 < Q) {N : ℕ} (hN : Q*x < N) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ N ∧ x < t/Q ∧ (t:ℝ)/Q ≤ x+1/Q := by
  let a := ⌊Q*x⌋₊
  have hl : (a:ℝ) ≤ Q*x := Nat.floor_le (mul_nonneg hQ.le hx)
  have hr : Q*x < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : a < N := by exact_mod_cast hl.trans_lt hN
  refine ⟨a+1, by omega, ha, ?_, ?_⟩
  · rw [lt_div_iff₀ hQ]
    push_cast
    linarith
  · rw [div_le_iff₀ hQ, add_mul, one_div, inv_mul_cancel₀ hQ.ne']
    push_cast
    linarith

/-- A grid change costs at most the change in exponent times the amplitude. -/
theorem gridLoss {x y H A : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hH : 0 ≤ H)
    (hA : 0 ≤ A) :
    A * exp (-2*x*H) - A * exp (-2*y*H) ≤ 2*A*H*(y-x) := by
  have hh := mul_nonneg (sub_nonneg.mpr hxy) hH
  have hm := mul_nonneg hx hH
  have he : exp (-2*x*H) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*(y-x)*H))
    (Real.exp_pos (-2*x*H)).le
  rw [← Real.exp_add, show (-2*x*H) + -2*(y-x)*H = -2*y*H by ring] at h
  have h' : exp (-2*x*H) - exp (-2*y*H) ≤ 2*H*(y-x) := by
    linarith [mul_nonneg hh (sub_nonneg.mpr he)]
  linarith [mul_le_mul_of_nonneg_left h' hA]

theorem left {x y H A C : ℝ} (hxy : x < y) (hH : 0 < H)
    (hA : 0 < A) (hc : C < A * exp (-2*y*H)) :
    C < A * exp (-2*x*H) := by
  refine hc.trans (mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) hA)
  exact mul_lt_mul_of_pos_right (by linarith) hH

end BOC.ZeroWindow

#print axioms BOC.ZeroWindow.integerTest
#print axioms BOC.ZeroWindow.next
#print axioms BOC.ZeroWindow.gridLoss
#print axioms BOC.ZeroWindow.left
