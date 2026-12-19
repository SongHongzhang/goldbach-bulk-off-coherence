import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightNearWedge

theorem fixedPair (x y z : ℤ) (h : x+y+z=0) (k : y=z) :
    x = -2*y := by omega

theorem removeFixed (x y z : ℝ) :
    (y-x)^2+(z-x)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x+y+z),sq_nonneg (y-z)]

theorem fold (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x-y)]

theorem integralLift (b t n : ℤ) (h : b*t=n) (u : ℤ) (k : t*u=1) :
    b=n*u := by rw [← h,mul_assoc,k,mul_one]

theorem traceLoss (a b c d u r : ℝ) (h : a=b+c) (j : u*r ≤ a)
    (k : b ≤ d*r) : (u-d)*r ≤ c := by nlinarith

theorem excess (t x y : ℝ) (a : t=1+x^2) (b : t≤y) :
    x^2 ≤ y-1 := by linarith

theorem countSmall (k r a b : ℝ) (h : 0 ≤ -k*a+(r-k)*b) :
    k*(a+b) ≤ r*b := by linarith

theorem rankCost (t w z m : ℝ) (h : m≤t) (j : t=w+z)
    (k : w ≤ m/2) : m/2 ≤ z := by linarith

theorem twoRows (a b c d u v : ℝ) :
    (u*d-v*c)^2+(a*v-b*u)^2 =
    (d^2+b^2)*u^2-2*(c*d+a*b)*u*v+(a^2+c^2)*v^2 := by ring

#print axioms fixedPair
#print axioms removeFixed
#print axioms fold
#print axioms integralLift
#print axioms traceLoss
#print axioms excess
#print axioms countSmall
#print axioms rankCost
#print axioms twoRows

end BOC.HeightNearWedge
