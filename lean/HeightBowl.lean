import Mathlib

namespace BOC.HeightBowl

theorem floor (v : ℝ) : 7/4 ≤ 2+v+v^2 := by nlinarith [sq_nonneg (v+1/2)]

theorem positive (v : ℝ) : 0 < 1+v/2+v^2/2 := by linarith [floor v]

theorem estimate (v : ℝ) :
    |2*Real.log (1+v/2+v^2/2)-v| ≤ 2*v^2 := by
  have h := positive v
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at l
  have c : (1+v/2+v^2/2)⁻¹ ≤ 1-v/2+v^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [sq_nonneg (v^2+v/4),sq_nonneg v]
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [Real.log_le_sub_one_of_pos h]

theorem factor (x t : ℝ) (ht : 0 < t) :
    2*t^2+t*x+x^2=t^2*(2+x/t+(x/t)^2) := by field_simp

theorem lowerLog (x : ℝ) (hx : |x| ≤ 1/2) :
    |Real.log (1+x)| ≤ 2*|x| := by
  have h : 0 < 1+x := by linarith [neg_le_abs x]
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at l
  have c : (1+x)⁻¹ ≤ 1+2*|x| := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (abs_nonneg x) (show 0 ≤ 1+2*x by linarith [neg_le_abs x]), neg_le_abs x]
  rw [abs_le]
  constructor
  · linarith
  · linarith [Real.log_le_sub_one_of_pos h,le_abs_self x]

theorem turn {F : Type*} [Field F] (x t z : F) (ht : t ≠ 0)
    (h : 2*t^2+t*x+x^2-t^2*z=0) : z=2+x/t+(x/t)^2 := by
  field_simp
  linear_combination -h

theorem independent {F : Type*} [Field F] (x t y z : F) (ht : t ≠ 0)
    (h : 2*t^2+t*x+x^2-t^2*y=0) (g : 2*t^2+t*x+x^2-t^2*z=0) :
    y = z := (turn x t y ht h).trans (turn x t z ht g).symm

theorem disjoint {F : Type*} [Field F] (x t : F) (ht : t=0) (hx : x=1) (z : F) :
    2*t^2+t*x+x^2-t^2*z=1 := by simp [ht,hx]

theorem first {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (h : ∀ i ∈ s, a i ≤ b i)
    (T : ℝ) (g : T ≤ ∑ i ∈ s, a i) : T ≤ ∑ i ∈ s, b i :=
  g.trans (Finset.sum_le_sum h)

theorem reserve (r x y : ℝ) (hr : 0 < r) (h : 0 ≤ x)
    (e : |2*r*x-y| ≤ 1/6000) : -1/3000 < y := by
  linarith [mul_nonneg hr.le h,le_abs_self (2*r*x-y)]

#print axioms floor
#print axioms positive
#print axioms estimate
#print axioms factor
#print axioms lowerLog
#print axioms turn
#print axioms independent
#print axioms disjoint
#print axioms first
#print axioms reserve

end BOC.HeightBowl
