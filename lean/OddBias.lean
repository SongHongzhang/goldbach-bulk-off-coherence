import Mathlib

open Finset

namespace BOC.OddBias

/-- A pair related by reflection has opposite labels. -/
theorem localBound {x y a M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ M) (hy' : y ≤ M) (ha : |a| ≤ 1) :
    2 * (x * y) ≤ M * ((1+a)*x + (1-a)*y) := by
  rw [abs_le] at ha
  have h₁ := mul_nonneg (mul_nonneg (show 0 ≤ 1+a by linarith) hx) (sub_nonneg.mpr hy')
  have h₂ := mul_nonneg (mul_nonneg (show 0 ≤ 1-a by linarith) hy) (sub_nonneg.mpr hx')
  linarith

/-- Pair mass bounds the smoothed mass in either orientation. -/
theorem reflection {ι : Type*} [Fintype ι] (r : Equiv.Perm ι)
    (w a : ι → ℝ) (M : ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ M)
    (ha : ∀ i, |a i| ≤ 1) (hr : ∀ i, a (r i) = -a i) :
    (∑ i, w i * w (r i)) ≤ M * ∑ i, (1+a i)*w i := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    localBound (hw i) (hw (r i)) (hu i) (hu (r i)) (ha i))
  have e : (∑ i, (1-a i)*w (r i)) = ∑ i, (1+a i)*w i := by
    rw [← Equiv.sum_comp r (fun i => (1+a i)*w i)]
    simp only [hr, sub_eq_add_neg]
  rw [← mul_sum, ← mul_sum, sum_add_distrib, e] at h
  linarith

/-- The integration of the exponential Taylor bound on [1/6,1]. -/
theorem primitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log t - t + t^2 / 4)
      ((1 - x + x^2/2) / x) x := by
  have h := ((Real.hasDerivAt_log hx.ne').sub (hasDerivAt_id' x)).add
    (((hasDerivAt_id' x).pow 2).div_const 4)
  convert h using 1
  simp
  field_simp
  ring

/-- A strict gap in the limiting inequalities when (1-beta) log q ≤ 1/30. -/
theorem gap {u a b : ℝ} (ha : (89:ℝ)/100 ≤ a)
    (hb : b ≤ (9:ℝ)/5 - 5/6 + 35/144 + 3/8)
    (hu : 5/6 - b/6 ≤ u) :
    (1:ℝ)/6 / 2 + (1/30)/(1/6+1/30) < a/2 * u := by
  have h : 0 < u := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) h.le]

/-- The argument survives a positive fraction of failed sums. -/
theorem loss {u z : ℝ}
    (hu : 845/1000 - (9/5 - 5/6 + 35/144 + 3/8)/6 ≤ u)
    (hz : (89:ℝ)/200 * (u-z) ≤ 1/4) :
    (1:ℝ)/60 < z := by linarith

end BOC.OddBias

#print axioms BOC.OddBias.localBound
#print axioms BOC.OddBias.reflection
#print axioms BOC.OddBias.primitive
#print axioms BOC.OddBias.gap
#print axioms BOC.OddBias.loss
