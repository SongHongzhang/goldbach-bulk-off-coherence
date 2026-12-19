import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace BOC.HeightBandInput

theorem endpoint (x a b h : ℤ) (ha : 0 < h) (hb : a+2*h ≤ b)
    (hs : (a ≤ x+h ∧ x+h ≤ b) ↔ ¬ (a ≤ x-h ∧ x-h ≤ b)) :
    (a-h ≤ x ∧ x < a+h) ∨ (b-h < x ∧ x ≤ b+h) := by omega

theorem clipLoss (x : ℝ) :
    (x - max (-1) (min 1 x))^2 ≤ (x^2)^2 := by
  rcases le_total x (-1) with hx|hx
  · rw [min_eq_right (by linarith : x ≤ 1), max_eq_left hx]
    nlinarith [sq_nonneg (x^2-1)]
  rcases le_total x 1 with hy|hy
  · rw [min_eq_right hy, max_eq_right hx, sub_self]
    nlinarith [sq_nonneg (x^2)]
  · rw [min_eq_left hy, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    nlinarith [sq_nonneg (x^2-1)]

theorem inside (x y : ℝ) (h : 0 ≤ x) (k : x ≤ 105)
    (h₁ : -1 ≤ y) (h₂ : y ≤ 1) : 0 ≤ x+1-y ∧ x+1-y ≤ 107 := by
  constructor <;> linarith

theorem energy (u v a b : ℝ) :
    (u+a)*(v+b)-u*v = u*b+v*a+a*b := by ring

theorem mixed (x y p q : ℝ) :
    (x-p)*(y-q) - x*y + p*q = -(x-p)*q-p*(y-q) := by ring

theorem readback (c e t a : ℝ) (h : -e ≤ c)
    (k : -(1:ℝ)/4608 ≤ t) (h₁ : 2*(c+t)-e ≤ a)
    (h₂ : e ≤ 1/6912) : -(1:ℝ)/1152 ≤ a := by linarith

theorem resolution (H : ℝ) (h : 0 < H) :
    H^2 * (H * H⁻¹^8) * H = H⁻¹^4 := by
  field_simp

#print axioms endpoint
#print axioms clipLoss
#print axioms inside
#print axioms energy
#print axioms mixed
#print axioms readback
#print axioms resolution

end BOC.HeightBandInput
