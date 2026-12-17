import Mathlib

namespace BOC.HeightTattler

theorem separate (p a b e : ℝ) (h : p+a+b=e) : a=e-b-p := by linarith

theorem split (x : ℝ) (hx : 2 < x) :
    2/(x-2)=1/(x-1)+x/((x-1)*(x-2)) := by
  have h1 : 0 < x-1 := by linarith
  have h2 : 0 < x-2 := by linarith
  field_simp
  ring

theorem delete (x : ℝ) (hx : 2 < x) :
    x/((x-1)*(x-2)) * ((x-1)/x) = 1/(x-2) := by
  have h1 : 0 < x-1 := by linarith
  have h2 : 0 < x-2 := by linarith
  have h3 : 0 < x := by linarith
  field_simp

theorem lowerCancel (t c f : ℝ) (ht : t = 500/13) :
    c*(1000/13*f-t*f)=c*t*f := by rw [ht]; ring

theorem upperCancel (t c f : ℝ) (ht : t = 500/13) (h : c ≠ 0) :
    c*(1000/13*f-(t*f-2/c))=c*t*f+2 := by
  rw [ht]
  field_simp
  ring

theorem lowerMargin (c l e : ℝ) (hc : 11/20 ≤ c) (hl : 109/100 ≤ l)
    (he : e ≤ 26/461) :
    16 < c*(500/13-4-2000/13*e)+2*l := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr he)]

theorem upperMargin (c : ℝ) (hc : c ≤ 29/50) :
    c*(500/13-1)+2 < 24 := by linarith

theorem ratio (m p s : ℝ) (hm : 16*s ≤ m+p) (hp : p ≤ 4*s) :
    12*s ≤ m ∧ 3*p ≤ m := by constructor <;> linarith

#print axioms separate
#print axioms split
#print axioms delete
#print axioms lowerCancel
#print axioms upperCancel
#print axioms lowerMargin
#print axioms upperMargin
#print axioms ratio

end BOC.HeightTattler
