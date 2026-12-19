import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightUplandPipit

theorem localDiv (p q : ℕ) (h : p ∣ q) (x y : ℤ) :
    (q:ℤ)*x - ((q/p:ℕ):ℤ)*y = ((q/p:ℕ):ℤ)*((p:ℤ)*x-y) := by
  have he : ((q/p:ℕ):ℤ)*p=q := by exact_mod_cast Nat.div_mul_cancel h
  rw [mul_sub,← mul_assoc,he]

theorem rounding (a b c d : ℝ) :
    (a+c)*(b+d)-a*b = c*b+a*d+c*d := by ring

theorem triangleWeight (a b l : ℝ) (ha : 0 ≤ a)
    (h : b ≤ l) : a*b ≤ a*l := mul_le_mul_of_nonneg_left h ha

theorem scaleError (u h t : ℝ) (hu : 0 ≤ u)
    (ha : u ≤ h*t) (hb : h ≤ 1) : 2*u+u*h ≤ 3*(h*t) := by
  nlinarith [mul_le_mul_of_nonneg_left hb hu]

theorem variation (a b c : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ c) :
    |a-b|+|b-c|=c-a := by
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂)]
  ring

theorem scaledDifference (a b t : ℝ) (ht : t ≠ 0) :
    ((t*a)^2-(t*b)^2)/((t*a)^2+(t*b)^2)=(a^2-b^2)/(a^2+b^2) := by
  simp only [mul_pow,← mul_sub,← mul_add]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ht)

theorem blockGram (p x y : ℝ) :
    (p*x-y)^2 = p^2*x^2-2*p*x*y+y^2 := by ring

#print axioms localDiv
#print axioms rounding
#print axioms triangleWeight
#print axioms scaleError
#print axioms variation
#print axioms scaledDifference
#print axioms blockGram

end BOC.HeightUplandPipit
