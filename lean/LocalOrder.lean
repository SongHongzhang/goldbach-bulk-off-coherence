import Mathlib

namespace BOC

theorem cubicStep (x : ℝ) (hx : 3 ≤ x) :
    (x / (x - 1)) ^ 3 ≤ (x + 1) / (x - 2) := by
  have h : 0 < x - 1 := by linarith
  have h' : 0 < x - 2 := by linarith
  rw [div_pow, div_le_div_iff₀ (by positivity) h']
  linarith only [show 0 ≤ 2 * x - 1 by linarith, show
    (x + 1) * (x - 1)^3 - x^3 * (x - 2) = 2*x-1 by ring]

theorem productBound (m : ℕ) :
    (∏ i ∈ Finset.range m, (3 * (i:ℝ) + 3) / (3 * i + 2)) ^ 3 ≤ 3 * (m:ℝ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_pow, Nat.cast_succ]
    have step := cubicStep (3 * (m:ℝ) + 3) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [show 3*(m:ℝ)+3-1 = 3*m+2 by ring, show 3*(m:ℝ)+3-2 = 3*m+1 by ring] at step
    refine (mul_le_mul ih step (by positivity) (by positivity)).trans ?_
    have hp : 0 < 3*(m:ℝ)+1 := by positivity
    rw [mul_div_cancel₀ _ hp.ne']
    exact le_of_eq (by ring)

theorem necessary (n R A M B J err C δ : ℝ)
    (hn : 0 < n) (hc : 1/2 ≤ C) (hd : δ ≤ n/100)
    (ha : 0 ≤ A) (hm : 4*C*n-δ ≤ M) (hb : B ≤ 2*C*(5/3)*n+δ)
    (he : -δ ≤ err) (hi : J = R-A-(M-B)-err)
    (hgoal : -n/1152 ≤ J) : n/4 ≤ R := by
  nlinarith [mul_le_mul_of_nonneg_right hc hn.le]

end BOC
#print axioms BOC.cubicStep
#print axioms BOC.productBound
#print axioms BOC.necessary
