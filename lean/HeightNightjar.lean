import Mathlib

namespace BOC.HeightNightjar

theorem triangle (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d) (hd' : d ≤ r) :
    0 ≤ (r-d)/r ∧ (r-d)/r ≤ 1 := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr hd') hr.le
  · rw [div_le_iff₀ hr]
    linarith

theorem realPair (a b c d : ℝ) :
    (a-b)*(c-d)=a*c-a*d-b*c+b*d := by ring

theorem reversed (a b c e x : ℝ)
    (ha : a ≤ x+e) (hb : x-e ≤ b) (hc : c ≤ e) :
    a-2*b+c ≤ -x+4*e := by linarith

theorem norm (x y : ℝ) : (x^2-y^2)^2+(2*x*y)^2=(x^2+y^2)^2 := by ring

theorem mass (d a b c e x : ℝ) (ha : a ≤ x+e) (hb : x-e ≤ b)
    (hc : c ≤ e) (hd : |a-2*b+c| ≤ d^2) : x-4*e ≤ d^2 := by
  rw [abs_le] at hd
  linarith

theorem recover (a b c d : ℝ) (hd : |a-2*b+c| ≤ d^2) :
    2*b-a-d^2 ≤ c := by rw [abs_le] at hd; linarith

theorem area (r : ℕ) :
    (r:ℚ)+2*((r:ℚ)*(r-1)/2)=(r:ℚ)^2 := by ring

#print axioms triangle
#print axioms realPair
#print axioms reversed
#print axioms norm
#print axioms mass
#print axioms recover
#print axioms area

end BOC.HeightNightjar
