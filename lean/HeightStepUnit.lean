import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepUnit

def eisen (x y : ℤ) : ℤ := x^2-x*y+y^2

theorem central (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    (1-a-b)^2+eisen a b=1+a*b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem neighbor (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    eisen (1-a) (1-b)=1-a*b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem unit (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    eisen a b=0 ∨ eisen a b=1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem odd (m : ℤ) : (4*m+1)%2=1 := by omega

theorem finite (m a b r s : ℝ) (hm : 0 < m) :
    m*((a+r)+(b-s)/m)-m*a-b=m*r-s := by
  field_simp
  ring

theorem height (m a b r s : ℤ) :
    (4*m+1)*(a+r)+4*(b-s)-((4*m+1)*a+4*b)=4*(m*r-s)+r := by ring

theorem directed (m r s i j : ℤ) :
    m*(2*r+i)-(2*s+j)=2*(m*r-s)+m*i-j := by ring

theorem absorb (m i j : ℤ) (hm : 0 ≤ m) (hi : 0 ≤ i ∧ i ≤ 1)
    (hj : 0 ≤ j) : |m*i-j| ≤ m+j := by
  rw [abs_le]
  constructor <;> nlinarith

theorem dimension (c t a : ℕ) (h : 2*c ≤ a+c) :
    2*c+t ≤ a+c+t := by omega

theorem gap (s : ℝ) (h : s ≥ -1/4608) (e : ℝ) (he : |e| ≤ 1/4608) :
    s+e ≥ -1/2304 := by
  rw [abs_le] at he
  linarith

#print axioms central
#print axioms neighbor
#print axioms unit
#print axioms odd
#print axioms finite
#print axioms height
#print axioms directed
#print axioms absorb
#print axioms dimension
#print axioms gap

end BOC.HeightStepUnit
