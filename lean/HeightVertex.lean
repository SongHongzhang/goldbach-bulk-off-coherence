import Mathlib

namespace BOC.HeightVertex

open Finset
variable {ι : Type*} [Fintype ι]

theorem bridge (d f g : ι → ℝ) :
    ∑ i, d i * ((f i)^2 + (g i)^2 - (f i-g i)^2) =
    2 * ∑ i, d i * f i * g i := by
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem middle (b s u : ℝ) :
    (3*b+3*s)*(3*b+3*u) - (3*b-3*s)*(3*b-3*u) =
    18*b*(s+u) := by ring

theorem outer (b s u : ℝ) :
    (3*b+3*s)*(3*b-u) - (3*b-3*s)*(3*b+u) =
    6*b*(3*s-u) := by ring

theorem squares :
    (3+399:ℤ)=402 ∧ (402+399:ℤ)=801 ∧
    (597+201:ℤ)=798 ∧ (201+198:ℤ)=399 ∧
    (1203:ℤ)*1199 > 1197*1201 ∧ (1203:ℤ)^2 > 1197^2 := by norm_num

theorem singles :
    (402:ℤ)*666+801*533 > 798*534+399*667 ∧
    (402:ℤ)^2+801^2 > 798^2+399^2 := by norm_num

theorem high : 3*402+402*801+798*Real.sqrt (402*801) < 776472 := by
  have h : Real.sqrt (402*801) < 568 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem low : 782136 < 597*798+198*399+402*Real.sqrt (798*399) := by
  have h : (564 : ℝ) < Real.sqrt (798*399) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem exponential (x y : ℝ) (hx : 0 < x) (h : 1007*x ≤ 1000*y) :
    1007/1000 ≤ y/x := by
  rw [le_div_iff₀ hx]; linarith

theorem overhead (a b t c : ℝ) (ha : a ≤ b+c) (hb : b+t ≤ a) :
    t ≤ c := by linarith

#print axioms bridge
#print axioms middle
#print axioms outer
#print axioms squares
#print axioms singles
#print axioms high
#print axioms low
#print axioms exponential
#print axioms overhead

end BOC.HeightVertex
