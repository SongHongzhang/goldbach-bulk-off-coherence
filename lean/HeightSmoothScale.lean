import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightSmoothScale

theorem exchange (a b c d : ℝ) (hab : b ≤ a) (hcd : d ≤ c) :
    a*d+b*c ≤ a*c+b*d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem scaleMatch (u w t s : ℝ) (h : u^2*t=w^2*s) (hs : s≠0) (ht : t≠0) :
    u^2/s=w^2/t := by
  apply (div_eq_div_iff hs ht).mpr
  exact h

theorem triangle (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem weight (a b m : ℝ) (h : a*m=b) :
    a^2*m=a*b := by rw [← h]; ring

theorem overlap (x y : ℝ) :
    2*x*y=x^2+y^2-(x-y)^2 := by ring

theorem sqLoss (d u : ℝ) (h : d=2-2*u) :
    1-u^2=d-d^2/4 := by rw [h]; ring

theorem moment (j : ℕ) : (j+16)*(j+1)^3 =
    (j+2)^4+11*j^3+27*j^2+17*j := by ring

theorem threshold (x y a b : ℝ) (h : a≤x) (k : b≤y)
    (p : 0≤a) (q : 0≤b) : a*b≤x*y :=
  mul_le_mul h k q (p.trans h)

theorem signStep (a b u v : ℝ) :
    (a*u-b*v)=(a-b)*u+b*(u-v) := by ring

#print axioms exchange
#print axioms scaleMatch
#print axioms triangle
#print axioms weight
#print axioms overlap
#print axioms sqLoss
#print axioms moment
#print axioms threshold
#print axioms signStep

end BOC.HeightSmoothScale
