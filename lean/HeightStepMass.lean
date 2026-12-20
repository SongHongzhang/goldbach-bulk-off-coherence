import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepMass

theorem nearLine (u : ℝ) (hu : u ≤ 1/1000000) :
    1/6 ≤ (1:ℝ)/3-127*10*u := by linarith

theorem leftEdge (u : ℝ) (hu : u ≤ 1/1000000) :
    (10+9)*u < (1:ℝ)/12 := by linarith

theorem squareTerm (x y : ℝ) (h : x = -y) : x*x=y*y := by
  rw [h]
  ring

theorem twoErrors (a b e f : ℝ) :
    (a+e)*(b+f)-a*b = e*(b+f)+a*f := by ring

theorem pairCost (a b e : ℝ) (he : 0 ≤ e) (ha : a ≤ e)
    (hb : b ≤ e) (h : e ≤ 1) (hb' : 0 ≤ b) : a+b+a*b ≤ 3*e := by
  nlinarith [mul_le_mul_of_nonneg_right ha hb', mul_le_mul_of_nonneg_left hb he]

theorem allocation (D F B η : ℝ) (hf : 0 < F) (hb : 0 < B+1) :
    -D*η+(2*(B+1)*D*η)/(8*(B+1))+F*(D/(4*F))*η = -D*η/2 := by
  field_simp
  ring

theorem slack (D d η e : ℝ) (hD : 0 ≤ D) (hd : η-e ≤ d)
    (hr : D*e+e ≤ D*η/4) :
    -D*d + D*η/2 + e ≤ -D*η/4 := by
  nlinarith [mul_le_mul_of_nonneg_left hd hD]

theorem margin (c d a x y z e : ℝ) (hc : c=1-d+a)
    (hx : c-e ≤ x) (hy : y ≤ 1-d+e)
    (hz : x-y-e ≤ z) (he : 6*e ≤ a) : a/2 ≤ z := by linarith

#print axioms nearLine
#print axioms leftEdge
#print axioms squareTerm
#print axioms twoErrors
#print axioms pairCost
#print axioms allocation
#print axioms slack
#print axioms margin

end BOC.HeightStepMass
