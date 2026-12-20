import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepCone

theorem signedTrace (p a : ℝ) (ha : a ≠ 0) :
    p - a*(p/a)=0 := by field_simp; ring

theorem nullSplit (x y z : ℝ) :
    ((x+y)^2-z^2)-((x-y)^2-z^2)=4*x*y := by ring

theorem sameSide (x y z : ℝ) :
    (x+y+z)^2-(x-y+z)^2+(x+y-z)^2-(x-y-z)^2=8*x*y := by ring

theorem opposite (x y : ℝ) :
    (x+y)^2+(x-y)^2=2*(x^2+y^2) := by ring

theorem isometric (p q a b : ℝ) :
    (p*a-q*b)^2+(p*b+q*a)^2=(p^2+q^2)*(a^2+b^2) := by ring

theorem leading (x y z t : ℝ) (h : x ≤ y+z) (ht : t=x+z) :
    2*x-t ≤ y := by linarith

theorem mix (a b t x : ℝ) (h : a ≤ b) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (1-t)*x+t*a ≤ x+t*b := by
  nlinarith [mul_nonneg ht hx, mul_le_mul_of_nonneg_left h ht]

theorem eigen (s r x : ℝ) :
    (1-s*x)^2-r^2=(1+r-s*x)*(1-r-s*x) := by ring

theorem strictExample :
    (1+1/8 : ℝ)/(1/2+1/128) - (1-1/8)/(1/2+1/128) < 1 := by
  norm_num

#print axioms signedTrace
#print axioms nullSplit
#print axioms sameSide
#print axioms opposite
#print axioms isometric
#print axioms leading
#print axioms mix
#print axioms eigen
#print axioms strictExample

end BOC.HeightStepCone
