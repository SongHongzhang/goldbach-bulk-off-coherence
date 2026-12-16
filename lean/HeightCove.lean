import Mathlib

namespace BOC.HeightCove

open Finset

theorem cancel (s m a b : ℝ) :
    ((1+s*m+a)+(1-s*m+b))/2 - 1 = (a+b)/2 := by ring

theorem expIdentity (x : ℝ) :
    Real.exp (2*x) + Real.exp (-(2*x)) - 2 = (Real.exp x - Real.exp (-x))^2 := by
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [two_mul, neg_add, Real.exp_add, Real.exp_add]
  nlinarith

theorem separate (s c d e : ℝ) :
    Real.exp (s*(c+d)) + Real.exp (s*(c-d)) -
    (Real.exp (s*(c+e)) + Real.exp (s*(c-e))) =
    Real.exp (s*c) * ((Real.exp (s*d)+Real.exp (-(s*d))) -
      (Real.exp (s*e)+Real.exp (-(s*e)))) := by
  simp only [sub_eq_add_neg, mul_add, mul_neg, Real.exp_add]

theorem variance (u v : ℝ) :
    (u+v)^2+(u-v)^2-2*u^2 = 2*v^2 := by ring

theorem meanSlope (c d e : ℝ) :
    (c+d)+(c-d) = (c+e)+(c-e) := by ring

theorem grid (y x r : ℝ) (hr : r ≠ 0) : r*((y+x/r)-y) = x := by
  field_simp
  ring

theorem errorBudget (v g b c : ℝ) (h : |v-g*b| ≤ c)
    (hb : 3*c ≤ g*b) : 2*c ≤ v := by linarith [(abs_le.mp h).1]

theorem oriented (u x y δ : ℝ) (he : |(x+y)/2-u| ≤ δ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : -δ ≤ u := by
  linarith [(abs_le.mp he).2]

#print axioms cancel
#print axioms expIdentity
#print axioms separate
#print axioms variance
#print axioms meanSlope
#print axioms grid
#print axioms errorBudget
#print axioms oriented

end BOC.HeightCove
