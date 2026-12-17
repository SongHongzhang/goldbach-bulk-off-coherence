import Mathlib

namespace BOC.HeightApapane

theorem split (w v u t r s h q : ℝ) :
    w*(h*t-q*s)-w*(h*u-q*r)+(v*(h*u-q*r)-v*(h*t-q*s)) =
    (w-v)*(h*(t-u)-q*(s-r)) := by ring

theorem plus (a b f g : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    max 0 ((a-f)-(b-g)) ≤ a+g ∧ |(a-f)-(b-g)| ≤ a+b+f+g := by
  rw [max_le_iff, abs_le]
  constructor <;> constructor <;> linarith

theorem upperMoment (x y c : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hc : x ≤ c) :
    x^2 ≤ c*y ∧ x^3 ≤ c^2*y := by
  have h : x^2 ≤ c*y := by nlinarith
  constructor
  · exact h
  nlinarith [mul_le_mul_of_nonneg_left h hx,
    mul_le_mul_of_nonneg_right hc (by nlinarith : 0 ≤ c*y)]

theorem negativeSwap (m a b : ℝ) (h : m ≤ a) (hb : b = -a) :
    m ≤ max 0 (-b) := le_trans (by linarith : m ≤ -b) (le_max_right _ _)

theorem forward (x t p : ℝ) (ht : t ≠ 0) :
    -x - (1-p)/t = (p-1-t*x)/t := by field_simp; ring

theorem centered (x t p q : ℝ) (ht : t ≠ 0) :
    ((1-p)-(1-q))/(2*t) - (-x) = -((p-q)/2-t*x)/t := by
  field_simp
  ring

theorem margin (a b s c : ℝ) (ha : c*s ≤ a)
    (hb : b ≤ c*s/2) : c*s/2 ≤ a-b := by linarith

#print axioms split
#print axioms plus
#print axioms upperMoment
#print axioms negativeSwap
#print axioms forward
#print axioms centered
#print axioms margin

end BOC.HeightApapane
