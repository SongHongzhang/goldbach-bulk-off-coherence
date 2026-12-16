import Mathlib

namespace BOC.HeightChord

theorem circle (a b v : ℝ) (h : a^2+b^2=1) :
    (1-a+v)^2+b^2 = ((1-a)^2+b^2)*(1+v)+v^2 := by linear_combination -v*h

theorem scale (v d : ℝ) (hd : 0 < d) :
    (d^2+v^2)*(1+v*d^2/(d^2+v^2)) = d^2*(1+v)+v^2 := by
  field_simp
  ring

theorem small (v d : ℝ) (hd : 0 < d) :
    |v*d^2/(d^2+v^2)| ≤ |v| := by
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg d),abs_of_pos (by positivity : 0 < d^2+v^2)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg v) (sq_nonneg v)]

theorem loss (v d : ℝ) (hd : 0 < d) :
    |v*d^2/(d^2+v^2)-v| = |v| * (v^2/(d^2+v^2)) := by
  have h : v*d^2/(d^2+v^2)-v = -(v*(v^2/(d^2+v^2))) := by field_simp; ring
  rw [h,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ v^2/(d^2+v^2))]

theorem upper (v d : ℝ) (hd : 0 < d) :
    v^2/(d^2+v^2) ≤ 1 ∧ v^2/(d^2+v^2) ≤ |v|/d := by
  constructor
  · rw [div_le_one (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hd, ← sq_abs v]
    nlinarith [mul_nonneg (abs_nonneg v) (sq_nonneg (d-|v|)),mul_nonneg (sq_nonneg |v|) hd.le]

theorem squeeze (t v : ℝ)
    (a : |Real.log (1+t)-t| ≤ 2*t^2) (b : |Real.log (1-t)+t| ≤ 2*t^2)
    (c : |t| ≤ |v|) :
    |(Real.log (1+t)-Real.log (1-t))/2-t| ≤ 2*v^2 := by
  have d := pow_le_pow_left₀ (abs_nonneg t) c 2
  rw [sq_abs,sq_abs] at d
  rw [abs_le] at a b ⊢
  constructor <;> linarith

theorem lower (a b v : ℝ) : b^2 ≤ (1-a+v)^2+b^2 := by nlinarith

theorem distinct {F : Type*} [Field F] (v w a : F)
    (h : 1+v=a) (g : 1+w=a) : v=w := add_left_cancel (h.trans g.symm)

theorem common {F : Type*} [Field F] (v a : F) (ht : (2:F) ≠ 0)
    (h : 1+v=a) (g : 1-v=a) : a=1 := by
  apply mul_left_cancel₀ ht
  linear_combination -h-g

theorem cancel (x t y : ℝ) (h : |x-t| ≤ y) (g : |t| ≤ y) :
    |x| ≤ 2*y := by
  rw [abs_le] at h g ⊢
  constructor <;> linarith

#print axioms circle
#print axioms scale
#print axioms small
#print axioms loss
#print axioms upper
#print axioms squeeze
#print axioms lower
#print axioms distinct
#print axioms common
#print axioms cancel

end BOC.HeightChord
