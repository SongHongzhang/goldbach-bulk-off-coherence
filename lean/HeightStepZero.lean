import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepZero

theorem diagonal (x y a b : ℝ) :
    (a*x)*(b*y)-a*b*((-x)*(-y)) = 0 := by ring

theorem withCross (x y c a : ℝ) :
    a*(x+y)^2 - a*(x^2+y^2)-c = 2*a*x*y-c := by ring

theorem nearTail (u : ℝ) (hu : u ≤ 1/1000000) :
    (1:ℝ)/8 < 1/4-127*10*u := by linarith

theorem smooth (t m r b : ℝ) (hm : 0 < m)
    (hr : 0 < r) (hb : b*t*m*r < 1) : b*t < 1/(m*r) := by
  rw [lt_div_iff₀ (mul_pos hm hr)]
  linarith

theorem powerGap (p i j : ℕ) (hji : i < j)
    (h : p ∣ 2^(j-i)-1) : p < 2^(j-i) := by
  have hx : 1 < (2:ℕ)^(j-i) := one_lt_pow₀ (by decide) (by omega)
  have hle := Nat.le_of_dvd (by omega : 0 < 2^(j-i)-1) h
  omega

theorem average (a b e t y : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hb : b ≤ t) (hy : y ≤ b*a+(1-b)*e)
    (hb' : 0 ≤ b) : y ≤ t*a+e := by
  nlinarith [mul_le_mul_of_nonneg_right hb ha, mul_nonneg hb' he]

theorem remove (x y u r e : ℝ) (h : x-y=u+r)
    (hr : -e ≤ r ∧ r ≤ e) : -e ≤ x-u-y ∧ x-u-y ≤ e := by
  constructor <;> linarith

#print axioms diagonal
#print axioms withCross
#print axioms nearTail
#print axioms smooth
#print axioms powerGap
#print axioms average
#print axioms remove

end BOC.HeightStepZero
