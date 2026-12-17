import Mathlib

namespace BOC.HeightWoodcreeper

theorem roots (l r t : ℝ) (hl : 0 < l) :
    1-(r+t)/l+r*t/l^2=(1-r/l)*(1-t/l) := by field_simp; ring

theorem coeff (x r t : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/7)
    (hr' : r ≤ 4) (ht : t=1 ∨ t=2) :
    |1-(r+t)*x|+r*t*x ≤ 1+2*x := by
  rcases ht with e|e <;> rw [e]
  · rw [abs_of_nonneg (by nlinarith)]
    linarith
  · rw [abs_of_nonneg (by nlinarith)]
    nlinarith

theorem pairCov (D b : ℝ) (h : D ≠ 0) :
    2*D*b-b^2/D=(2*D^2-b)*b/D := by field_simp

theorem variance (D b a : ℝ) (h : D ≠ 0) :
    a-2*(b/D)*b+(b/D)^2*D=a-b^2/D := by field_simp; ring

theorem normalize (D b I V : ℝ) (hb : b ≠ 0) (hv : V ≠ 0) :
    D/b*(b/V*I)=D/V*I := by field_simp

theorem budget (D b V m : ℝ) (hd : D ≠ 0) (hb : b=2*D^2)
    (hv : V ≠ 0) (hm : m ≠ 0) :
    (D/b)^2*(2*D^2/m)/V^2=1/(2*m*V^2) := by rw [hb]; field_simp

theorem lengthChoice (V h : ℝ) (hv : V ≠ 0) (hh : h ≠ 0) :
    h/((h^2/V^2)*V^2)=1/h := by field_simp

theorem isolate (p q e : ℝ) (a : p+q=e) : p=e-q := by linarith

#print axioms roots
#print axioms coeff
#print axioms pairCov
#print axioms variance
#print axioms normalize
#print axioms budget
#print axioms lengthChoice
#print axioms isolate

end BOC.HeightWoodcreeper
