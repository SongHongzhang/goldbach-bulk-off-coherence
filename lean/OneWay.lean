import Mathlib

namespace BOC.OneWay
open Finset
variable {ι : Type*}

theorem budget {A B w : ℝ} (h : A/(A+B) < w) (hp : 0 < A+B) :
    -B*w+A*(1-w) < 0 := by
  linarith [(div_lt_iff₀ hp).mp h]

theorem lower {z : ℂ} (h : ‖1-z‖ ≤ 1/2) : 1/2 ≤ ‖z‖ := by
  have a := norm_sub_le (1-z) (-z)
  rw [sub_neg_eq_add, sub_add_cancel, norm_one, norm_neg] at a
  linarith

theorem bound (s : Finset ι) (c : ι → ℂ) (d : ι → ℝ) (x D : ℝ)
    (hx : 0 ≤ x) (hd : ∀ j ∈ s, D ≤ d j) :
    ‖∑ j ∈ s, c j * (Real.exp (-x*d j) : ℂ)‖ ≤
      (∑ j ∈ s, ‖c j‖) * Real.exp (-x*D) := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hd j hj) (neg_nonpos.mpr hx))) (norm_nonneg _)

theorem distance {x D a : ℝ} (hx : 0 < x)
    (h : 1/2 ≤ Real.exp a * Real.exp (-x*D)) :
    D ≤ (a+Real.log 2)/x := by
  rw [← Real.exp_add, one_div, ← Real.exp_log (by norm_num : (0:ℝ) < 2),
      ← Real.exp_neg, Real.exp_le_exp] at h
  rw [le_div_iff₀ hx]
  linarith

theorem near {a b : ℂ} (h : 1/2 ≤ ‖a+b‖) (hb : ‖b‖ ≤ 1/4) :
    1/4 ≤ ‖a‖ := by
  linarith [norm_add_le a b]

theorem unavoidable {m x : ℝ} (h : 1/4 ≤ m*Real.exp (-x)) :
    Real.exp x / 4 ≤ m := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

theorem paid (s : Finset ι) (a b c : ι → ℝ) {w : ℝ}
    (hw : 0 ≤ w) (ha : ∀ j ∈ s, w ≤ a j) (hb : ∀ j ∈ s, w ≤ b j) :
    w^2*(∑ j ∈ s, |c j|) ≤ ∑ j ∈ s, |c j| * a j * b j := by
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [pow_two, mul_comm (w*w), mul_assoc |c j| (a j)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ha j hj) (hb j hj) hw
    (hw.trans (ha j hj))) (abs_nonneg _)

end BOC.OneWay
#print axioms BOC.OneWay.budget
#print axioms BOC.OneWay.lower
#print axioms BOC.OneWay.bound
#print axioms BOC.OneWay.distance
#print axioms BOC.OneWay.near
#print axioms BOC.OneWay.unavoidable
#print axioms BOC.OneWay.paid
