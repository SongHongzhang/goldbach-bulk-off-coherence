import Mathlib

open Finset Real
noncomputable section
namespace BOC.WideWindow

/-- When the missing factor is even, a free small odd prime is available
unless we already have a small odd factor in the mandatory part. -/
theorem free {d b : ℕ} (hb : b = 2 ∨ b = 6) (hd : b ∣ d)
    (h3 : ¬3 ∣ d/b) (h5 : ¬5 ∣ d/b) :
    (b = 2 ∧ ¬3 ∣ d) ∨ (b = 6 ∧ 3 ∣ d ∧ ¬5 ∣ d) := by
  rcases hb with rfl | rfl <;> omega

/-- Selecting a prime greater than H has probability at most log p / (H log H). -/
theorem large {ι : Type*} (s : Finset ι) (p : ι → ℝ) {H : ℝ}
    (hH : 1 < H) (hp : ∀ i ∈ s, H < p i)
    (hs : ∑ i ∈ s, log (p i) ≤ 2*H) :
    (∑ i ∈ s, 1/p i) ≤ 2 / log H := by
  have ht : 0 < H := by linarith
  have hl := log_pos hH
  calc
    _ ≤ ∑ i ∈ s, log (p i) / (H*log H) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := hp i hi
      rw [div_le_div_iff₀ (ht.trans hi') (mul_pos ht hl), one_mul, mul_comm (log _)]
      exact mul_le_mul hi'.le (log_le_log ht hi'.le) hl.le (ht.trans hi').le
    _ ≤ 2*H / (H*log H) := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right hs (mul_pos ht hl).le
    _ = _ := by field_simp

/-- The new tail is small and the singular series can only increase. -/
theorem insertSmall {S S' a T T' b M : ℝ} (hS : 0 ≤ S) (hm : S ≤ S')
    (hM : S' ≤ M) (ha : 0 ≤ a) (hT : 0 ≤ T) (hb : 0 ≤ b) (ht : T' ≤ b) :
    S*(a-T)-M*b ≤ S'*(a-T') := by
  nlinarith [mul_nonneg hS hT, mul_le_mul_of_nonneg_right hm ha,
    mul_le_mul_of_nonneg_left ht (hS.trans hm), mul_le_mul_of_nonneg_right hM hb]

/-- Convert a width estimate for each grid to the conductor scale. -/
theorem scale {L k H h R : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hh : 0 < h) (hR : 0 ≤ R) (hb : k*L ≤ H) :
    R/(H*√h) ≤ R/(L*k*√h) := by
  rw [mul_comm L k]
  exact div_le_div_of_nonneg_left hR (by positivity)
    (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _))

end BOC.WideWindow

#print axioms BOC.WideWindow.free
#print axioms BOC.WideWindow.large
#print axioms BOC.WideWindow.insertSmall
#print axioms BOC.WideWindow.scale
