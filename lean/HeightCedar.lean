import Mathlib

namespace BOC.HeightCedar

open Finset

theorem geometricLog (x : ℝ) (hx : x ≤ 1/2) :
    -Real.log (1-x) ≤ x + 2*x^2 := by
  have h1 : 0 < 1-x := by linarith
  rw [← Real.log_inv]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem noReplacement {ι : Type*} [DecidableEq ι] (s a : Finset ι) (w : ι → ℝ)
    (b : ℝ) (ha : a ⊆ s) (hw : ∀ i ∈ a, w i ≤ b) :
    (∑ i ∈ s, w i) - a.card*b ≤ ∑ i ∈ s \ a, w i := by
  have h := sum_le_card_nsmul a w b hw
  rw [nsmul_eq_mul] at h
  linarith [sum_sdiff ha (f := w)]

theorem logScale (k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    2 * k * Real.log (Real.sqrt (k/L)) = k * (Real.log k - Real.log L) := by
  rw [Real.log_sqrt (by positivity),Real.log_div hk.ne' hL.ne']
  ring

theorem transition (t k L : ℝ) (ht : 0 < t) (hk : 0 < k) (hL : 0 < L)
    (hl : Real.log t = L) :
    t + k*(1 + Real.log L - Real.log k) =
      k*(t/k - L + 2*Real.log L + 1 + Real.log (t/k/L)) := by
  rw [Real.log_div (by positivity) hL.ne', Real.log_div ht.ne' hk.ne', hl]
  field_simp
  ring

theorem tailGap (t k z S : ℝ) (hs : 4*k ≤ S) :
    t - z + 2*k - S ≤ (t + k - z) - 3*k := by linarith

theorem firstReturn (k m : ℕ) :
    (m^k)^2 = m^(2*k) := by rw [← pow_mul,mul_comm k 2]

theorem direction (A T b N : ℝ) (ha : A = T+b) (hb : b ≤ -1)
    (he : |N-A| < -b/2) : N < T - 1/2 := by
  linarith [(abs_lt.mp he).2]

#print axioms geometricLog
#print axioms noReplacement
#print axioms logScale
#print axioms transition
#print axioms tailGap
#print axioms firstReturn
#print axioms direction

end BOC.HeightCedar
