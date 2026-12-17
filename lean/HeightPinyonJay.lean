import Mathlib

namespace BOC.HeightPinyonJay

theorem complement (x d : ℤ) (h : d ∣ x-1) : d ∣ 1-x := by
  rw [← neg_sub]
  exact dvd_neg.mpr h

theorem unitTest (p x : ℤ) (h : p ∣ x) (hp : ¬ p ∣ 1) : ¬ p ∣ 1-x := by
  intro g
  apply hp
  simpa using dvd_add g h

theorem squareKernel (x : ℝ) : 2*(1-x)-(1-x^2)=(1-x)^2 := by ring

theorem kernelBound (x : ℝ) (hx : 0 ≤ x) :
    2*(1-Real.exp (-x))^2 ≤ 2*x - 1 + Real.exp (-(2*x)) := by
  let f : ℝ → ℝ := fun y => 2*y-3+4*Real.exp (-y)-Real.exp (-(2*y))
  have hd (y : ℝ) : HasDerivAt f (2*(1-Real.exp (-y))^2) y := by
    have h := (((((hasDerivAt_id' y).const_mul 2).sub_const 3).add
      ((hasDerivAt_id' y).neg.exp.const_mul 4)).sub
      ((hasDerivAt_id' y).const_mul 2).neg.exp)
    convert h using 1
    simp only [Pi.neg_apply]
    rw [show -(2*y) = -y + -y by ring, Real.exp_add]
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun y => (hd y).differentiableAt) (fun y => by rw [(hd y).deriv]; positivity)
  have hz := hm hx
  simp [f] at hz
  rw [show -(2*x) = -x + -x by ring, Real.exp_add] at hz ⊢
  nlinarith

theorem derivativeIdentity (y : ℝ) :
    2-4*y+2*y^2=2*(1-y)^2 := by ring

theorem determinantFloor (r u v q t : ℝ)
    (h : r*u ≥ r*v+q) (ht : 0 ≤ t) :
    t*r*u - t*q ≥ t*r*v := by
  nlinarith [mul_le_mul_of_nonneg_left h ht]

theorem sumError (r j l b d : ℝ) (hr : 0 < r)
    (h : l^2 ≤ d*b) (h' : 2*l^2/r ≥ j) : j ≤ 2*d*b/r := by
  apply h'.trans
  exact div_le_div_of_nonneg_right (by linarith) hr.le

#print axioms complement
#print axioms unitTest
#print axioms squareKernel
#print axioms kernelBound
#print axioms derivativeIdentity
#print axioms determinantFloor
#print axioms sumError

end BOC.HeightPinyonJay
