import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightLongPipit

theorem triangle (t m : ℝ) (ht : t ≠ 0) :
    t-2*(m-m*(m+1)/(2*t)) = 1-(t-m)*(1-(t-m))/t := by
  field_simp
  ring

theorem low (t : ℝ) (ht : t ≠ 0) : 1-t*(1-t)/t = t := by
  field_simp
  ring

theorem saw (t : ℝ) : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (2*t-1)]

theorem subtract (main tail full low : ℝ) :
    full + (low-tail) - low - (full-main) = -(tail-main) := by ring

theorem localYes (p : ℝ) (hp : p ≠ 1) :
    1+(1/(p-1))/p-(p/(p-1))/(p^2) = 1 := by
  by_cases hz : p=0
  · simp [hz]
  have h : p-1 ≠ 0 := sub_ne_zero.mpr hp
  field_simp
  ring

theorem divisorYes (p u : ℝ) (hp : p ≠ 1) :
    (1-u)*(1+p/(p-1)*u) = 1+1/(p-1)*u-p/(p-1)*u^2 := by
  have h : p-1 ≠ 0 := sub_ne_zero.mpr hp
  field_simp
  ring

theorem localNo (p : ℝ) (hp : p ≠ 0) :
    1+(-p/(p-1)^2)/p = 1-1/(p-1)^2 := by
  by_cases h : p-1=0
  · simp [h]
  field_simp
  ring

theorem oddEven (x y : ℝ) : ((x+y)/2)^2-((x-y)/2)^2=x*y := by ring

theorem calibration (a c t r : ℝ) (h : a = 1-c+t-r) :
    c-1-t+a+r=0 := by linarith

#print axioms triangle
#print axioms low
#print axioms saw
#print axioms subtract
#print axioms localYes
#print axioms divisorYes
#print axioms localNo
#print axioms oddEven
#print axioms calibration

end BOC.HeightLongPipit
