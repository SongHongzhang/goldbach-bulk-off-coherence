import Mathlib

namespace BOC.HeightNutcracker

theorem pair (x y : ℝ) :
    min x y * max x y = x*y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

theorem half (x y h r : ℝ) (hx : |x-h| ≤ r)
    (hy : 0 ≤ y) : |y*h-y*x| ≤ y*r := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hy, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left hx hy

theorem reserve (a b p q r : ℝ) (h : 4*a ≤ b+r)
    (ha : p ≤ a+r) (hb : b ≤ 2*q) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    p ≤ q+2*r := by linarith

theorem deficit (a b r : ℝ) (h : a ≤ b+r) (hr : 0 ≤ r) :
    a-min a b ≤ r := by
  rcases le_total a b with h₁|h₁
  · rw [min_eq_left h₁]; linarith
  · rw [min_eq_right h₁]; linarith

theorem cancel (a b c d : ℝ) :
    (a-b)*(c-d)=a*c-b*c-(a-b)*d := by ring

theorem full (d r s h : ℝ) (hr : |r-2*h*d| ≤ s) :
    |(-r)+2*h*d| ≤ s := by
  rw [show -r+2*h*d = -(r-2*h*d) by ring, abs_neg]
  exact hr

theorem harmonic : (138:ℚ)/130 > 1+1/20 := by norm_num

#print axioms pair
#print axioms half
#print axioms reserve
#print axioms deficit
#print axioms cancel
#print axioms full
#print axioms harmonic

end BOC.HeightNutcracker
