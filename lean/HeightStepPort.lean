import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepPort

theorem complement (x : ℤ) (h : x=0 ∨ x=1) : x^2+(1-x)^2=1 := by
  rcases h with rfl|rfl <;> decide

theorem row (u x : ℤ) : u+x*(1-u)=u+x-u*x := by ring

theorem clearBlock (u a b t : ℤ) :
    (u*t+a)-a*(b*t+1)=(u-a*b)*t := by ring

theorem center (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    2-a*b=2^(1-(a*b).toNat) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

theorem adjacent (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    1+a*b=2^((a*b).toNat) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

theorem counts (p q a b : ℝ) :
    (2*p+a)+(p-a+3*q-b)+b=3*(p+q) := by ring

theorem value (p q a b z : ℝ) :
    (2*p+a)+(p-a+3*q-b)*z+b*z^2 =
      (2+z)*p+3*z*q+(1-z)*(a-z*b) := by ring

theorem readout (m a b : ℝ) (h : m ≠ 0) (k : m ≠ 1) :
    m^2/(m-1)*((1-1/m)*(a-(1/m)*b)) = m*a-b := by
  have e : m-1 ≠ 0 := sub_ne_zero.mpr k
  field_simp

theorem lower (z x y w : ℝ) (h : 0 ≤ z) (t : z ≤ 1)
    (a : 0 ≤ x) (b : 0 ≤ y) :
    (x+y+w)*z^2 ≤ x+y*z+w*z^2 := by
  have e := mul_nonneg (sub_nonneg.mpr t) h
  have f : 0 ≤ 1-z^2 := by nlinarith
  nlinarith [mul_nonneg a f, mul_nonneg b e]

#print axioms complement
#print axioms row
#print axioms clearBlock
#print axioms center
#print axioms adjacent
#print axioms counts
#print axioms value
#print axioms readout
#print axioms lower

end BOC.HeightStepPort
