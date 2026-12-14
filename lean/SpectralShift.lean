import Mathlib

namespace BOC.SpectralShift

open Finset

theorem imaginary (x t : ℝ) (ht : 0 < t) :
    1 + (-(t * (t^2/(x^2+t^2))))/t = x^2/(x^2+t^2) := by
  field_simp
  ring

theorem endpoint (p t : ℝ) (z : ℂ) :
    ((t : ℂ)*Complex.I*(z^2-(p : ℂ))).im = t*((z^2).re-p) := by
  simp [Complex.mul_im]

theorem conjugateDiff (a b c : ℂ) :
    (a-b+c).im - (star b - star c).im = a.im := by
  simp

theorem pair (z w : ℂ) (hz : |z.re| ≤ 1) (hw : |w.re| ≤ 1) :
    |(z*w).im| ≤ |z.im| + |w.im| := by
  rw [Complex.mul_im, add_comm (|z.im|)]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hz
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hw

theorem hs {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (K : ι × ι → ℝ) (h : ∑ i ∈ s, v i ^ 2 = 1) :
    (∑ a ∈ s ×ˢ s, |K a| * |v a.1 * v a.2|)^2 ≤ ∑ a ∈ s ×ˢ s, K a ^ 2 := by
  have hv : ∑ a ∈ s ×ˢ s, |v a.1 * v a.2|^2 = 1 := by
    rw [sum_product]
    simp only [sq_abs, mul_pow, ← mul_sum, h, mul_one]
  have hy := sum_mul_sq_le_sq_mul_sq (s ×ˢ s) (fun a => |K a|)
    (fun a => |v a.1 * v a.2|)
  rw [hv, mul_one] at hy
  simpa only [sq_abs] using hy

theorem cost {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (H : ∑ i ∈ s, w i ^ 2 ≤ 1) (C : ∑ i ∈ s, z i ^ 2 ≤ 1) :
    (∑ i ∈ s, w i * z i)^2 ≤ 1 :=
  (sum_mul_sq_le_sq_mul_sq s w z).trans
    ((mul_le_mul_of_nonneg_right H (sum_nonneg fun i _ => sq_nonneg (z i))).trans
      (by simpa using C))

end BOC.SpectralShift
#print axioms BOC.SpectralShift.imaginary
#print axioms BOC.SpectralShift.endpoint
#print axioms BOC.SpectralShift.conjugateDiff
#print axioms BOC.SpectralShift.pair
#print axioms BOC.SpectralShift.hs
#print axioms BOC.SpectralShift.cost
