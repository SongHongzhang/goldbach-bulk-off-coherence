import Mathlib

namespace BOC.HeightCut

theorem jump (m x : ℤ) (h : 0 ≤ x) (hx : x < m) :
    (2*x < m → 0 < m-2*x ∧ m-2*x ≤ m) ∧
    (m < 2*x → 0 < 2*m-2*x ∧ 2*m-2*x < m) := by
  omega

theorem hit (d w : ℝ) (h : 4*w ≤ d) :
    w + d/4 ≤ d/2 := by linarith

theorem decay (a b d g : ℝ) (hg : 0 ≤ g) (ha : d/2 ≤ a)
    (h : b ≤ (d-a)+a*(1-g)) : b ≤ d*(1-g/2) := by
  nlinarith

theorem contract {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : ι → ℂ) (M : ι → κ → ℂ) (u : ℝ)
    (h : ∀ i, ∑ j, ‖M i j‖ ≤ u) :
    ∑ j, ‖∑ i, z i * M i j‖ ≤ (∑ i, ‖z i‖) * u := by
  calc
    _ ≤ ∑ j, ∑ i, ‖z i * M i j‖ := by
      exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ i, ‖z i‖ * ∑ j, ‖M i j‖ := by
      rw [Finset.sum_comm]
      simp_rw [norm_mul, Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem reciprocal (u : ℝ) (hu' : u ≤ 1) (r : ℕ) :
    (1-u)^r * (1+r*u) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    have h : 0 ≤ (r:ℝ)+1 := by positivity
    nlinarith [mul_nonneg h (sq_nonneg u)]

theorem width (s r w v : ℝ) (hw : 1 ≤ w) (hr : s-4*w ≤ r)
    (hv : 1/6 < v) (h : v*(16*w^2+r) ≤ 16*w^2) :
    s < 84*w^2 := by
  by_cases hb : 16*w^2+r ≤ 0
  · nlinarith
  · nlinarith [mul_lt_mul_of_pos_right hv (lt_of_not_ge hb)]

theorem mask (t r a b : ℝ) (ha : |a-b| ≤ r+r) (h : r < t/16) :
    |a-b| < t/8 := by linarith

#print axioms jump
#print axioms hit
#print axioms decay
#print axioms contract
#print axioms reciprocal
#print axioms width
#print axioms mask
end BOC.HeightCut
