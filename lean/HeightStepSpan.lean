import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepSpan

theorem roots (s t c : ℝ) :
    (s^2+c)*(t^2+c) - (s*t+c)^2 = c*(s-t)^2 := by ring

theorem compare (x y s t c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (ha : 2*x^2=s^2+c) (hb : 2*y^2=t^2+c) :
    s*t+c ≤ 2*x*y := by
  have h : (2*x*y)^2 - (s*t+c)^2 = c*(s-t)^2 := by
    calc
      _ = (2*x^2)*(2*y^2) - (s*t+c)^2 := by ring
      _ = _ := by rw [ha,hb]; exact roots s t c
  nlinarith [mul_nonneg hx hy,mul_nonneg hc (sq_nonneg (s-t))]

theorem phase (x y a b : ℝ) :
    2*x*y - (x*y-a*b) = x*y + a*b := by ring

theorem residual (x y a b : ℝ) :
    (x^2+a^2)*(y^2+b^2) - (x*y+a*b)^2=(x*b-y*a)^2 := by ring

theorem chord (p q : ℝ) (hp : 0 < p) (hq : p < q) :
    (q-p)^2/(2*q^2-2*p^2)=(q-p)/(2*(q+p)) := by
  have h : 0 < 2*q^2-2*p^2 := by nlinarith
  have z : 0 < 2*(q+p) := by linarith
  rw [div_eq_div_iff h.ne' z.ne']
  ring

theorem slope (a b p q : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (p-q)/a*a+q/b*b=p := by
  field_simp
  ring

theorem gap (a b c x y : ℝ) (ha : 2*x-a=c) (hb : 2*y-b=c) (t : ℝ) :
    2*(t*x+(1-t)*y)-(t*a+(1-t)*b)=c := by
  linear_combination t*ha+(1-t)*hb

theorem critical (l x y z : ℝ) (hx : 0 < x)
    (hy : y ≤ z) (hz : z < l*x) : y/x < l := by
  rw [div_lt_iff₀ hx]
  exact hy.trans_lt hz

#print axioms roots
#print axioms compare
#print axioms phase
#print axioms residual
#print axioms chord
#print axioms slope
#print axioms gap
#print axioms critical

end BOC.HeightStepSpan
