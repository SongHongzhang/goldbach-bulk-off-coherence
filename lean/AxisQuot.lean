import Mathlib

namespace BOC.AxisQuot

theorem tune {a : ℝ} (ha : Real.exp a = 1+2*a) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    Real.exp (a*c) = 1+2*a*c := by
  rcases hc with hc|hc <;> simp [hc, ha]

theorem lower (x : ℝ) : 1-x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

theorem upper {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1-x+x^2 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  apply le_of_mul_le_mul_left _ (show 0 < x+1 by positivity)
  nlinarith [pow_nonneg hx 3]

theorem defect {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(1+y)*Real.exp (-x)-(1+y-x)| ≤ x^2 + y*x := by
  rw [abs_le]
  have h := mul_le_mul_of_nonneg_left (lower x) hy
  have h' := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) hy
  constructor
  · nlinarith [lower x]
  · nlinarith [upper hx]

theorem row {a c x : ℝ} (ha : Real.exp a = 1+2*a) (ha' : 0 < a)
    (hc : c = 0 ∨ c = 1) (hx : 0 ≤ x) :
    |Real.exp (a*c-x) - (1+2*a*c-x)| ≤ x^2 + 2*a*c*x := by
  rw [sub_eq_add_neg (a*c), Real.exp_add, tune ha hc]
  apply defect hx
  rcases hc with hc|hc <;> rw [hc] <;> positivity

theorem sumRows {α : Type*} [Fintype α] (a : ℝ) (ha : Real.exp a = 1+2*a)
    (ha' : 0 < a) (c x : α → ℝ) (hc : ∀ i, c i = 0 ∨ c i = 1) (hx : ∀ i, 0 ≤ x i) :
    |∑ i, (Real.exp (a*c i-x i) - (1+2*a*c i-x i))| ≤
      ∑ i, ((x i)^2 + 2*a*c i*x i) :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => row ha ha' (hc i) (hx i))

theorem centerCharge {l a : ℝ} (hl : 0 < l) (c k : ℝ) :
    2*a*c - a*k/l = (a/l)*(2*l*c-k) := by field_simp

theorem cross {u : ℝ} (hu : 0 < u) (x y : ℝ) :
    2*x*y ≤ u*x^2+y^2/u := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  nlinarith [sq_nonneg (u*x-y)]

#print axioms tune
#print axioms lower
#print axioms upper
#print axioms defect
#print axioms row
#print axioms sumRows
#print axioms centerCharge
#print axioms cross

end BOC.AxisQuot
