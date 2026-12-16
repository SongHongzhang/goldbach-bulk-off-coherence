import Mathlib

namespace BOC.AxisTilt

open Finset

theorem entropySplit (s h t a b : ℝ) :
    a*(h+s)+b*(t+s) = a*h+b*t+(a+b)*s := by ring

theorem compare (a b c d e z t : ℝ) (h : b*t + d - e ≤ z*c) :
    -a - b + d - e ≤ -a - b - b*t + z*c := by linarith

theorem shift {ι : Type*} (s : Finset ι) (u i k : ι → ℝ) (z : ℝ) :
    ∑ x ∈ s, u x * (z * (k x - i x)) =
      z * (∑ x ∈ s, u x * k x) - z * (∑ x ∈ s, u x * i x) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  ring

theorem bound (m x : ℝ) (h₀ : 0 ≤ x) (hm : x ≤ m) :
    x^2 ≤ m*x := by nlinarith

theorem variance (x y m : ℝ) (h : y ≤ m*x) :
    y-x^2 ≤ m^2/4 := by nlinarith [sq_nonneg (m-2*x)]

theorem cancel (a b t e m v : ℝ) :
    (a + t*e + m*v) + (b - t*e + m*v) - (a+b) = 2*m*v := by ring

theorem squeeze (g l f c t : ℝ) (ht : 0 < t) (h : l ≤ f)
    (k : f ≤ l + c*t^2) :
    (g-l)/t - c*t ≤ (g-f)/t ∧ (g-f)/t ≤ (g-l)/t := by
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    nlinarith
  · exact div_le_div_of_nonneg_right (by linarith) ht.le

theorem gate (l p m : ℝ) : l ≤ (p-m+l)/2 ↔ l ≤ p-m := by
  constructor <;> intro h <;> linarith

end BOC.AxisTilt

#print axioms BOC.AxisTilt.entropySplit
#print axioms BOC.AxisTilt.compare
#print axioms BOC.AxisTilt.shift
#print axioms BOC.AxisTilt.bound
#print axioms BOC.AxisTilt.variance
#print axioms BOC.AxisTilt.cancel
#print axioms BOC.AxisTilt.squeeze
#print axioms BOC.AxisTilt.gate
