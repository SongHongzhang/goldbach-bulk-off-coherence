import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepRange

theorem unitPair (p : ℝ) (hp : 2 < p) :
    p*(p-2)/(p-1)^2 = 1-1/(p-1)^2 := by
  have h : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem zeroPair (p : ℝ) (hp : 2 < p) :
    (p*(p-2)/(p-1)^2)*((p-1)/(p-2)) = p/(p-1) := by
  have h : p-1 ≠ 0 := by linarith
  have h' : p-2 ≠ 0 := by linarith
  field_simp

theorem upper (x y r s c w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r ≤ w) (hs : 2*c ≤ s) :
    x*r-y*s ≤ x*w-2*c*y := by nlinarith

theorem lower (x y r s c b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 2*c ≤ r) (hs : s ≤ 2*c+b) :
    x*r-y*s ≥ 2*c*x-(2*c+b)*y := by nlinarith

theorem scale (e c : ℝ) : 2*e*(4*c)^2=32*e*c^2 := by ring

theorem combine (a b c y ε δ : ℝ) (hc : 0 < c) (hb : c ≤ b)
    (hu : a-2*c*y ≤ ε) (hl : (2*c+b)*y ≤ δ) :
    a ≤ ε+2*c*δ/(2*c+b) := by
  have h : 0 < 2*c+b := by linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_right (show a-ε ≤ 2*c*y by linarith) h.le,
    mul_le_mul_of_nonneg_left hl hc.le]

theorem simple (a b c y ε δ : ℝ) (hb : c ≤ b)
    (hy : 0 ≤ y) (hu : a-2*c*y ≤ ε) (hl : (2*c+b)*y ≤ δ) :
    a ≤ ε+2*δ/3 := by nlinarith

theorem split (a y c b ε δ : ℝ) (hu : a-2*c*y ≤ ε) (hl : (2*c+b)*y ≤ δ) :
    a+b*y ≤ ε+δ := by linarith

theorem adapt (s x : ℝ) (hs : 0 < s) : x-(x/s)*s=0 := by
  rw [div_mul_cancel₀ _ hs.ne', sub_self]

#print axioms unitPair
#print axioms zeroPair
#print axioms upper
#print axioms lower
#print axioms scale
#print axioms combine
#print axioms simple
#print axioms split
#print axioms adapt

end BOC.HeightStepRange
