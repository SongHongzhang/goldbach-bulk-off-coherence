import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightOneFold

theorem forbidden (p : ℝ) (hp : 1 < p) : 1-(p-1)/(p-1)=0 := by
  rw [div_self (by linarith : p-1 ≠ 0), sub_self]

theorem allowed (p : ℝ) (hp : 1 < p) : 1+1/(p-1)=p/(p-1) := by
  have h : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem weight (m d r : ℝ) (hm : m ≠ 0) (hd : d ≠ 0) :
    (1/m)*(m*d)^2*(r/d)=r*(m*d) := by field_simp

theorem kernel (m d u : ℝ) (hm : m ≠ 0) :
    (1/m)*(m*d)^2*u=m*d^2*u := by field_simp

theorem congruence (x y l d : ℤ) (he : x = y+l*d) : l ∣ x-y := by
  rw [he, add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem center (u v w : ℝ) : (u+v-2*w) = (u-w)+(v-w) := by ring

theorem dual (z C : ℝ) (k : 0 ≤ C) (a : z^2 ≤ C*z) :
    z ≤ C := by nlinarith

theorem sparse (x y z : ℝ) (a : |x| ≤ 141) (b : |y| ≤ 141)
    (c : |z| ≤ 141) : |x+y-2*z| ≤ 564 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem paired (c e t a : ℝ) (h : -e ≤ c)
    (k : -(1:ℝ)/4608 ≤ t) (h₁ : 2*(c+t)-e ≤ a)
    (h₂ : e ≤ 1/6912) : -(1:ℝ)/1152 ≤ a := by linarith

#print axioms forbidden
#print axioms allowed
#print axioms weight
#print axioms kernel
#print axioms congruence
#print axioms center
#print axioms dual
#print axioms sparse
#print axioms paired

end BOC.HeightOneFold
