import Mathlib

namespace BOC.HeightSunangel

theorem localMass (x r : ℝ) :
    1-2*r*x + r^2*x^2=(1-r*x)^2 := by ring

theorem variation (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/5) (r : ℝ) (hr : r=1 ∨ r=2) :
    |1-2*r*x| + r^2*x ≤ 1 := by
  rcases hr with e|e <;> rw [e] <;> rw [abs_of_nonneg (by linarith)] <;> linarith

theorem centered (t u b : ℝ) :
    (t-2*b)*(u-2*b) = t*u-2*b*(t+u)+4*b^2 := by ring

theorem odd (c b : ℝ) :
    c - 2*b*(b+b)+4*b^2/2=c-2*b^2 := by ring

theorem diagonal (x y a : ℝ) : (x+y)^2-a*(x+y)=x*(x-a)+y*(y-a)+2*x*y := by ring

theorem weight (n h v : ℝ) :
    (h^2/2)*(n*h*v/2)=n*h^3*v/4 := by ring

theorem relative (h v : ℝ) (hh : 0 < h) (hv : 0 < v) :
    (h^2/v^2)/(h^3*v)=1/(h*v^3) := by field_simp

theorem smoothing (h v g : ℝ) (hh : 0 < h) (hv : 0 < v) (hg : 0 < g) :
    (h^3*v*g)/(h^3*v*g^2)=1/g ∧ h^3*v*g^2*h^2/h^5=v*g^2 := by
  constructor <;> field_simp

#print axioms localMass
#print axioms variation
#print axioms centered
#print axioms odd
#print axioms diagonal
#print axioms weight
#print axioms relative
#print axioms smoothing

end BOC.HeightSunangel
