import Mathlib

namespace BOC.HeightStitchbird

def swap : Fin 4 → Fin 4 := ![3,2,1,0]

theorem involution (i : Fin 4) : swap (swap i) = i := by
  fin_cases i <;> rfl

theorem moving (i : Fin 4) : swap i ≠ i := by
  fin_cases i <;> decide

theorem positions (x y q : ℤ) :
    (x+q)+y=x+y+q ∧ x+(y-q)=x+y-q ∧ (x+q)+(y-q)=x+y := by omega

theorem gain (x a y b h r : ℝ) :
    (a*(h-r) - y*r) - (x*(h-r)-b*r)
      = (h-r)*(a-x)-r*(y-b) := by ring

theorem substitute (u f g p q h r : ℝ) :
    (h-r)*(u-f-(-g))-r*(-p-(-q)) - h*u =
    (h-r)*(g-f) + r*(p-q-u) := by ring

theorem magnitude (h r d e : ℝ) (hr : 0 ≤ r) (hh : r ≤ h)
    (h1 : |d| ≤ h) (h2 : |e| ≤ h) :
    |(h-r)*d-r*e| ≤ h*h := by
  rw [abs_le] at *
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left h2.1 hr, mul_le_mul_of_nonneg_left h2.2 hr]

theorem smallShift (d h v u a b : ℝ) (hh : 0 ≤ h) (hv : 0 ≤ v)
    (hu : u ≤ d) (ha : a ≤ d) (hb : b ≤ d) :
    h*u+v*(a+b) ≤ h*d+2*v*d := by nlinarith

#print axioms involution
#print axioms moving
#print axioms positions
#print axioms gain
#print axioms substitute
#print axioms magnitude
#print axioms smallShift

end BOC.HeightStitchbird
