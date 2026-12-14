import Exterior

open MeasureTheory Finset
namespace BOC.JointDensity

theorem conductor {ε D U : ℝ} (he : 0 ≤ ε)
    (hd : D ≤ 1/5 - ε) (hu : U ≤ 1/5 - ε/4 - D + ε/16) :
    (5/2)*(2*D + U) ≤ 1 - (5/2)*ε := by linarith

theorem contour {p r t : ℝ} (hp : p ≤ 1/5) (hr : r ≤ 1/5) (ht : t ≤ 1/5) :
    p + r + 2*(56/100 - 1 + t) ≤ -8/100 := by linarith

theorem completion (ε : ℝ) :
    2*(ε/100 + ε/10) - ε/2 = -(28/100)*ε := by ring

/-- Normalization may depend on the output frequency. -/
theorem normalized (s : Finset ℤ) (f : Bool → ℝ → ℂ) (b : ℤ → Bool)
    (x : ℤ → ℝ) {n B : ℝ} (hn : 0 < n)
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict (Set.Ioc 0 1)))
    (hB : ∀ i, (∫ t in (0:ℝ)..1, ‖f i t‖ ^ 2) ≤ B)
    (hx : ∀ j ∈ s, n * |x j| ≤
      ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (f (b j)) j‖) :
    ∑ j ∈ s, (x j)^2 ≤ 2*B / n^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hn), mul_comm, mul_sum]
  refine le_trans (sum_le_sum fun j hj => ?_) (Exterior.two s f b hf hB)
  simpa only [mul_pow, sq_abs] using
    pow_le_pow_left₀ (mul_nonneg hn.le (abs_nonneg (x j))) (hx j hj) 2

theorem loss (s : Finset ℤ) (w e : ℤ → ℝ) {c η B : ℝ} (hc : 0 < c)
    (hw : ∀ j ∈ s, w j < -c)
    (he : ∀ j ∈ s, -η + e j ≤ w j)
    (hη : η ≤ c/2) (hB : ∑ j ∈ s, (e j)^2 ≤ B) :
    (s.card : ℝ) ≤ 4*B/c^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hc)]
  have ht : ∑ _j ∈ s, c^2 ≤ ∑ j ∈ s, 4*(e j)^2 := by
    refine sum_le_sum fun j hj => ?_
    have h : c ≤ -(2*e j) := by linarith [hw j hj, he j hj]
    nlinarith [pow_le_pow_left₀ hc.le h 2]
  rw [← mul_sum, sum_const, nsmul_eq_mul] at ht
  linarith

end BOC.JointDensity

#print axioms BOC.JointDensity.conductor
#print axioms BOC.JointDensity.contour
#print axioms BOC.JointDensity.completion
#print axioms BOC.JointDensity.normalized
#print axioms BOC.JointDensity.loss
