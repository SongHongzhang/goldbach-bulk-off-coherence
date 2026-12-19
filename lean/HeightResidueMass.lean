import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightResidueMass

theorem invertStep (u v b d k j : ℤ) (h : d*u-b*v=1) :
    d*(u*k+b*j)-b*(v*k+d*j)=k := by
  calc
    _ = (d*u-b*v)*k := by ring
    _ = k := by rw [h, one_mul]

theorem stepBack (u v b d k j : ℤ) (h : d*u-b*v=1) :
    u*(v*k+d*j)-v*(u*k+b*j)=j := by
  calc
    _ = (d*u-b*v)*j := by ring
    _ = j := by rw [h, one_mul]

theorem localDensity (p : ℝ) (hp : 1 < p) :
    (1-p⁻¹^2)*(p/(p+1))=1-p⁻¹ := by
  have ha : p ≠ 0 := by linarith
  have hb : p+1 ≠ 0 := by linarith
  field_simp
  ring

theorem layerCost (M g W d J : ℝ) (hg : 0 < g) (hd : 0 < d) (hJ : 0 < J) :
    (M/g)*(W*g/(d*J))=M*W/(d*J) := by
  field_simp

theorem tailPrime (p Y W : ℝ) (hp : 0 < p) :
    (W/p)*(Y/p)^2*p=W*Y^2/p^2 := by
  field_simp

theorem difference (x y : ℝ) : (x-y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x+y)]

theorem localMoment (p : ℝ) (hp : 2 ≤ p) :
    ((p-1)^2+(p-2))/(p-1) ≤ p := by
  rw [div_le_iff₀ (by linarith : 0 < p-1)]
  nlinarith

theorem weight (d v u : ℝ) (hd : 0 < d) (hv : 0 < v) :
    (v/d^2)*(u/v)=d*u/d^3 := by
  field_simp

theorem signMass (a b c d : ℝ) :
    (a-b+c-d)^2-(a-b-c+d)^2=4*(a-b)*(c-d) := by ring

#print axioms invertStep
#print axioms stepBack
#print axioms localDensity
#print axioms layerCost
#print axioms tailPrime
#print axioms difference
#print axioms localMoment
#print axioms weight
#print axioms signMass

end BOC.HeightResidueMass
