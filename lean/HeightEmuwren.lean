import Mathlib

namespace BOC.HeightEmuwren

theorem support (r t x : ℝ) (h : 0 < x) :
    2*r*t ≤ r^2*x+t^2/x := by
  field_simp
  nlinarith [sq_nonneg (r*x-t)]

theorem pin (p b x w : ℝ) (hx : 1 ≤ x) (hp : b*w ≤ p) (h : 0 ≤ p) :
    p+b*w ≤ p*x+b*w/x := by
  have h₁ : 0 < x := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ p*x-b*w by nlinarith)]

theorem difference (p b g : ℝ) (hg : g^2=4*p*b) :
    (p+b-g)*(p+b+g)=(b-p)^2 := by nlinarith

theorem cross (p b : ℝ) : 8*(p+b/4)-5*(p+b)=3*(p-b) := by ring

theorem restore (u w : ℝ) (hw : w ≤ 1) (h : u ≤ 1) :
    u-w*u ≤ 1-w := by nlinarith

theorem sandwich (g f d x : ℝ)
    (ha : f ≤ g-d/x) (hb : g ≤ f+d) :
    d/x ≤ g-f ∧ g-f ≤ d := by
  constructor <;> linarith

theorem factor (x w : ℝ) (hx : 1 ≤ x) (hw : 0 ≤ w) :
    w-w/x ≤ (x-1)*w := by
  have h : 0 < x := by linarith
  field_simp
  nlinarith [mul_nonneg hw (sq_nonneg (x-1))]

#print axioms support
#print axioms pin
#print axioms difference
#print axioms cross
#print axioms restore
#print axioms sandwich
#print axioms factor

end BOC.HeightEmuwren
