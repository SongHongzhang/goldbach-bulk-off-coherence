import Mathlib

namespace BOC.HeightPond

open Finset

noncomputable def part (z : ℝ) (i : ℕ) : ℝ := (1+z^i)*(1+z^(6-i))

theorem center (z : ℝ) :
    part z 1 - part z 2 = z*(1-z)^2*(1+z+z^2) := by
  norm_num [part]
  ring

theorem shifted (z : ℝ) :
    part z 3 - part z 2 = -(z^2*(1-z)^2) := by
  norm_num [part]
  ring

theorem ratio (z : ℝ) (hz : 0 < z) (h : z < 1) :
    (part z 1-part z 2)/(part z 2-part z 3) = 1/z+1+z := by
  rw [center, ← neg_sub (part z 3), shifted, neg_neg]
  have h0 : 1-z ≠ 0 := by linarith
  field_simp

theorem block (m c k z : ℝ) :
    c*part z 1+(m-c-k)*part z 2+k*part z 3 - m*part z 2 =
      z*(1-z)^2*(c*(1+z+z^2)-k*z) := by
  linear_combination c * center z + k * shifted z

theorem logarithm (x : ℝ) (hx : -(1/2) ≤ x) :
    |Real.log (1+x)-x| ≤ 2*x^2 := by
  have h : 0 < 1+x := by linarith
  have h₀ := Real.log_le_sub_one_of_pos h
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h₁
  have hh : (1+x)⁻¹ ≤ 1-x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x]

theorem clip (k a : ℝ) (ha : 0 < a) (hk : 0 ≤ k) :
    0 ≤ k-min k a ∧ k-min k a ≤ k^2/a := by
  rw [le_div_iff₀ ha]
  rcases le_total k a with h | h
  · rw [min_eq_left h]
    constructor <;> nlinarith
  · rw [min_eq_right h]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h hk, sq_nonneg a]

theorem depthFour (z : ℝ) : z+z^3-2*z^2 = z*(1-z)^2 := by ring

theorem depthFive (z : ℝ) : z+z^4-(z^2+z^3) = z*(1-z)^2*(1+z) := by ring

theorem logRange (u v d : ℝ) (hu : 1 ≤ u) (hv : u ≤ v) (hd : v ≤ d) :
    (v-u)/d ≤ Real.log v-Real.log u ∧ Real.log v-Real.log u ≤ v-u := by
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  have hd' : 0 < d := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hu' hv')
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hv' hu')
  rw [Real.log_div hu'.ne' hv'.ne', le_sub_iff_add_le, le_div_iff₀ hv'] at h₁
  rw [Real.log_div hv'.ne' hu'.ne', le_sub_iff_add_le, le_div_iff₀ hu'] at h₂
  constructor
  · apply le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hv) hv' hd)
    rw [div_le_iff₀ hv']
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hv)]

theorem bound (x y d g : ℝ) (hd : 0 < d) (hx : x ≤ d*g) (hy : g/d ≤ y) :
    x ≤ d^2*y := by
  rw [div_le_iff₀ hd] at hy
  nlinarith [mul_le_mul_of_nonneg_left hy hd.le]

#print axioms center
#print axioms shifted
#print axioms ratio
#print axioms block
#print axioms logarithm
#print axioms clip
#print axioms depthFour
#print axioms depthFive
#print axioms logRange
#print axioms bound

end BOC.HeightPond
