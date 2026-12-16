import Mathlib

namespace BOC.AxisHull

open Finset

theorem expTangent (x z : ℝ) :
    Real.exp z * (x-z) ≤ Real.exp x - Real.exp z := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-z))
    (Real.exp_pos z).le
  rw [← Real.exp_add, show z+(x-z)=x by ring] at e
  linarith

theorem convexSum {ι : Type*} (s : Finset ι) (x z : ι → ℝ)
    (h : 0 ≤ ∑ i ∈ s, Real.exp (z i) * (x i-z i)) :
    ∑ i ∈ s, Real.exp (z i) ≤ ∑ i ∈ s, Real.exp (x i) := by
  have e := h.trans (sum_le_sum (fun i _ => expTangent (x i) (z i)))
  rw [sum_sub_distrib] at e
  exact sub_nonneg.mp e

theorem telescope (x y z a b : ℝ) :
    ((x+a)-(y+b))+(y+b-z) = x-z+a := by ring

theorem equalStep (w y : ℝ) (h : 0 ≤ w) :
    w * Real.exp y + Real.exp (-y) - 2*Real.sqrt w =
      (Real.sqrt w*Real.exp (y/2) - Real.exp (-(y/2)))^2 := by
  have e : Real.exp y = Real.exp (y/2)^2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have f : Real.exp (-y) = Real.exp (-(y/2))^2 := by
    rw [sq, ← Real.exp_add, show -(y/2)+-(y/2) = -y by ring]
  have g : Real.exp (y/2)*Real.exp (-(y/2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [e,f,sub_sq,mul_pow,Real.sq_sqrt h]
  linear_combination 2 * Real.sqrt w * g

theorem massSplit {ι : Type*} (s : Finset ι) (w : ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (1 - ∑ i ∈ s, w i) + ∑ i ∈ s, (Real.sqrt (w i) - b)^2 =
      1 + s.card*b^2 - 2*b * ∑ i ∈ s, Real.sqrt (w i) := by
  have e : ∀ i ∈ s, (Real.sqrt (w i) - b)^2 =
      w i - 2*b*Real.sqrt (w i) + b^2 := by
    intro i hi
    rw [sub_sq, Real.sq_sqrt (hw i hi)]
    ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

theorem bounds (z : ℝ) (h : 0 ≤ z) (e : z ≤ 1) :
    (2-2*z)/2 ≤ 1-z^2 ∧ 1-z^2 ≤ 2-2*z := by
  constructor <;> nlinarith [sq_nonneg (z-1)]

theorem rankOne (z t : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ t) (he : t ≤ 1) :
    1+z-(Real.sqrt t + Real.sqrt (z*(1-t)))^2 =
      (Real.sqrt (1-t) - Real.sqrt z * Real.sqrt t)^2 := by
  rw [Real.sqrt_mul hz, add_sq, sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht,
    Real.sq_sqrt hz, Real.sq_sqrt (sub_nonneg.mpr he)]
  ring

end BOC.AxisHull

#print axioms BOC.AxisHull.expTangent
#print axioms BOC.AxisHull.convexSum
#print axioms BOC.AxisHull.telescope
#print axioms BOC.AxisHull.equalStep
#print axioms BOC.AxisHull.massSplit
#print axioms BOC.AxisHull.bounds
#print axioms BOC.AxisHull.rankOne
