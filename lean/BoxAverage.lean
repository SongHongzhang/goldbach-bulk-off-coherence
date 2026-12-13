import Mathlib

open MeasureTheory intervalIntegral Finset

namespace BOC.BoxAverage

/-- A shift only costs the two end intervals, even when the boxes are disjoint. -/
theorem box {f : ℝ → ℝ} {a h w C : ℝ} (hh : 0 ≤ h) (hw : 0 < w)
    (hi : ∀ u v, IntervalIntegrable f volume u v)
    (hf : ∀ u, |f u| ≤ C) :
    |((∫ u in a..a+w, f u) - ∫ u in a+h..a+w+h, f u) / w| ≤
      C * (2*h/w) := by
  have tail (z : ℝ) : |∫ u in z..z+h, f u| ≤ C * h := by
    have t := norm_integral_le_of_norm_le_const (a := z) (b := z+h) (C := C)
      (f := f) (fun x _ => by rw [Real.norm_eq_abs]; exact hf x)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] using t
  rw [integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    abs_div, abs_of_pos hw, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  apply (abs_sub _ _).trans
  linarith [tail a, tail (a+w)]

/-- The factors from distinct small primes use different box widths. -/
theorem cost (h : ℕ → ℝ) (c s : ℝ) (n : ℕ) :
    (∏ i ∈ range n, 2 * h i / (c / ((i+1 : ℕ) : ℝ)^s)) =
    (2/c)^n * (n.factorial : ℝ)^s * ∏ i ∈ range n, h i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      pow_succ, div_div_eq_mul_div, Real.mul_rpow (by positivity) (by positivity)]
    ring

/-- Charge the loss of two logarithms to a fixed prefix. -/
theorem prefixCost {ι : Type*} (s : Finset ι) {v : ι → ℝ} {z : ℝ}
    (hz : 0 < z) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hb : ∀ i ∈ s, v i ≤ z) :
    (∏ i ∈ s, v i)^2 / z^(2*s.card) ≤ 1 := by
  have h : (∏ i ∈ s, v i) ≤ z ^ s.card := by
    simpa using prod_le_prod₀ hv hb
  rw [mul_comm 2, pow_mul]
  apply div_le_one_of_le₀ _ (by positivity)
  exact pow_le_pow_left₀ (prod_nonneg hv) h _

theorem margin {a β s δ θ : ℝ} (h : s - 1 + a + β + δ < θ) :
    s + a - (1 - β - δ) - θ < 0 := by linarith

end BOC.BoxAverage

#print axioms BOC.BoxAverage.box
#print axioms BOC.BoxAverage.cost
#print axioms BOC.BoxAverage.prefixCost
#print axioms BOC.BoxAverage.margin
