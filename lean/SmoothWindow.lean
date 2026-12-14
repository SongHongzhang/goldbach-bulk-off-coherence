import Mathlib

namespace BOC.SmoothWindow

open Finset

theorem kernel (x w : ℂ) (hw : w ≠ 0) (h : x-w ≠ 0) :
    1/(x-w) = -((-w)*x/(x-w)+w)/w^2 := by
  field_simp
  ring

theorem diagonal (x w : ℂ) (hw : w ≠ 0) :
    -((-w)/(x-w))^2/w^2 = -(1/(x-w)^2) := by
  by_cases h : x-w = 0
  · simp [h]
  field_simp

theorem taylor (a b c d : ℂ) :
    (a + d*b + d^2*c/2) + Complex.I *
      (Complex.I*a + Complex.I*d*b + Complex.I*d^2*c/2) = 0 := by
  linear_combination (a + d*b + d^2*c/2) * Complex.I_sq

theorem ordinary {m : ℝ} (hm : 0 < m) :
    (1-2/m)^2*(1+1/m)^2 + (1/m)^2*(m+1)^2/m =
      1-1/m-1/m^2+5/m^3+4/m^4 := by
  field_simp
  ring

theorem exceptional {m : ℝ} (hm : 0 < m) :
    (1-2/(m+1))^2*(1+1/m)^2 + (1/(m+1))^2*(m+1)^2/m =
      1-1/m+1/m^2 := by
  field_simp
  ring

theorem localHS {ι : Type*} (s t : Finset ι) (v : ι → ℝ)
    (K : ι × ι → ℝ) (h : ∑ i ∈ t, v i ^ 2 = 1) :
    (∑ a ∈ s ×ˢ t, |K a| * |v a.1 * v a.2|)^2 ≤
      (∑ a ∈ s ×ˢ t, K a ^ 2) * ∑ i ∈ s, v i^2 := by
  have hv : ∑ a ∈ s ×ˢ t, |v a.1 * v a.2|^2 = ∑ i ∈ s, v i ^ 2 := by
    rw [sum_product]
    simp only [sq_abs, mul_pow, ← mul_sum, h, mul_one]
  have hy := sum_mul_sq_le_sq_mul_sq (s ×ˢ t) (fun a => |K a|)
    (fun a => |v a.1 * v a.2|)
  rw [hv] at hy
  simpa only [sq_abs] using hy

end BOC.SmoothWindow
#print axioms BOC.SmoothWindow.kernel
#print axioms BOC.SmoothWindow.diagonal
#print axioms BOC.SmoothWindow.taylor
#print axioms BOC.SmoothWindow.ordinary
#print axioms BOC.SmoothWindow.exceptional
#print axioms BOC.SmoothWindow.localHS
