import Mathlib

namespace BOC.AxisMirror
open Finset

theorem equalNorm (z w : ℂ) :
    ‖z * w‖ = ‖z * (star w)‖ := by simp

theorem separate {x y u v : ℤ} (hx : x % 5 = 1) (hy : y % 5 = 1)
    (hu : u % 5 = 1) (hv : v % 5 = 1) :
    x+y ≠ -(u+v) := by omega

theorem decode {A x y u v : ℤ} (hn : x ≠ y)
    (h₁ : (A*x + x^2)-(A*y + y^2) = (A*u + u^2)-(A*v + v^2))
    (h₂ : |(x^2-y^2)-(u^2-v^2)| < A) : x = u ∧ y = v := by
  have e : A*((x-y)-(u-v)) = -((x^2-y^2)-(u^2-v^2)) := by linarith
  have h : (x-y)-(u-v) = 0 := by
    by_contra k
    have hk : (1 : ℤ) ≤ |(x-y)-(u-v)| := abs_pos.mpr k
    have ha : 0 ≤ A := le_trans (abs_nonneg _) h₂.le
    have hh := mul_le_mul_of_nonneg_left hk ha
    rw [mul_one, ← abs_of_nonneg ha, ← abs_mul, e, abs_neg] at hh
    linarith [abs_of_nonneg ha]
  have s : (x-y)*(x+y) = (x-y)*(u+v) := by
    conv_rhs => rw [show x-y=u-v by linarith]
    linear_combination h₁ - A*h
  have := mul_left_cancel₀ (sub_ne_zero.mpr hn) s
  omega

theorem opposite {p b : ℝ} :
    p*(p*(1+1-(1-b))) = p^2*(1+b) ∧
    p*(p*(1+(1-b)-1)) = p^2*(1-b) := by constructor <;> ring

theorem loss {p u : ℝ} (h : u*p ≤ 1/5000) :
    2*u*(2*p)^3 ≤ p^2/250 := by
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg p), sq_nonneg p]

theorem plus {p r : ℝ} (hr : (199:ℝ)/100 * p^2 ≤ r) :
    (19:ℝ)/10 * p^2 ≤ r*(100/101)^2 := by nlinarith [sq_nonneg p]

theorem minus {p r : ℝ} (hr : r ≤ (1:ℝ)/1000 * p^2) :
    r ≤ (1:ℝ)/100 * (100/101*p)^2 := by nlinarith [sq_nonneg p]

theorem parityGap {a b c : ℝ} (ha : 0 < a) (hb : 19/10*a ≤ b)
    (hc : c ≤ 1/100*a) : b-a ≥ 9/10*a ∧ c-a ≤ -(9/10)*a := by
  constructor <;> linarith

#print axioms equalNorm
#print axioms separate
#print axioms decode
#print axioms opposite
#print axioms loss
#print axioms plus
#print axioms minus
#print axioms parityGap

end BOC.AxisMirror
