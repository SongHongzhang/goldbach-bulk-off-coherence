import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepCommon

theorem complement (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    (a+b-1)^2+(a-b)^2=1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

theorem both (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    (a+b-1)^2=a*b+(1-a)*(1-b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

theorem localValue (m r t s : ℝ) :
    r+(t-s)/m-t/m=r-s/m := by ring

theorem arch (m r t s : ℝ) (hm : 0 < m) :
    ((4*m+1)*r+4*(t-s)-4*t)/(4*m)=r-s/m+r/(4*m) := by
  field_simp
  ring

theorem sign (x y : ℝ) :
    (x+y)^2+(x-y)^2=2*(x^2+y^2) := by ring

theorem common (p z g u v k : ℝ) (hp : p=g+u) (hz : z=k^2*g+v) :
    (p+z)/(1+k^2)-p=(v-k^2*u)/(1+k^2) := by
  have h : 0 < 1+k^2 := by nlinarith [sq_nonneg k]
  rw [hp,hz]
  field_simp
  ring

theorem stability (u v k e : ℝ) (hu : |u| ≤ e) (hv : |v| ≤ e) :
    |(v-k^2*u)/(1+k^2)| ≤ e := by
  have h : 0 < 1+k^2 := by nlinarith [sq_nonneg k]
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_le]
  rw [abs_le] at hu hv
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu.1 (sq_nonneg k),
    mul_le_mul_of_nonneg_left hu.2 (sq_nonneg k)]

theorem relative (a b t : ℝ) (h : a ≤ b+1/4608) (hb : b ≤ t+1/4608)
    (ha : -1/2304 ≤ a) : -1/1152 ≤ t := by linarith

theorem gap (x y : ℝ) (hx : -1/2304 ≤ x) (hy : x-y ≤ 1/2304) :
    -1/1152 ≤ y := by linarith

#print axioms complement
#print axioms both
#print axioms localValue
#print axioms arch
#print axioms sign
#print axioms common
#print axioms stability
#print axioms relative
#print axioms gap

end BOC.HeightStepCommon
