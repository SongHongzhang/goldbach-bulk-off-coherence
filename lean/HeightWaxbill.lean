import Mathlib

namespace BOC.HeightWaxbill

theorem invariant (u r p q t : ℤ) :
    u*(p+r*t)+r*(q-u*t)=u*p+r*q := by ring

theorem collision {K : Type*} [Field K] (u r p q t : K) (hr : r ≠ 0)
    (hp : p+r*t=0) : q-u*t=0 ↔ u*p+r*q=0 := by
  have e : u*p+r*q = r*(q-u*t) := by linear_combination u*hp
  rw [e, mul_eq_zero, or_iff_right hr]

theorem monotoneCost (A B a b : ℝ) (hab : b ≤ a) (h : B ≤ A) :
    (A+a*B)*(1+b) ≤ (A+b*B)*(1+a) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h)]

theorem localRatio (x : ℝ) (hx : 2 < x) :
    (1+2/(x-2))/(1+1/(x-1))=(x-1)/(x-2) := by
  have h : 0 < x-1 := by linarith
  have k : 0 < x-2 := by linarith
  have j : 0 < x := by linarith
  field_simp
  ring

theorem roundCost (d h : ℝ) (hh : 1 ≤ h) :
    d^2*(1+h)^2 ≤ 4*d^2*h^2 := by
  have h' : (1+h)^2 ≤ 4*h^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg d)]

theorem factor (t : ℝ) (ht : t ≤ 487/1000) :
    2*(1-t)/((1-t)/2)^2 = 8/(1-t) ∧ 8/(1-t) ≤ 8000/513 := by
  have h : 0 < 1-t := by linarith
  constructor
  · field_simp; ring
  · rw [div_le_iff₀ h]; linarith

theorem twoEnds (a b s : ℝ) (ha : 0 ≤ a) (hb : b ≤ s) :
    a*b ≤ a*s := mul_le_mul_of_nonneg_left hb ha

#print axioms invariant
#print axioms collision
#print axioms monotoneCost
#print axioms localRatio
#print axioms roundCost
#print axioms factor
#print axioms twoEnds

end BOC.HeightWaxbill
