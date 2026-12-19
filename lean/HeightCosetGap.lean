import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightCosetGap

theorem localFactor (p : ℝ) (hp : 2 ≤ p) :
    p * (p - 2) ≤ (p - 1)^2 ∧ p ≤ 2*(p-1) := by
  constructor <;> nlinarith

theorem markBudget (a bad collision : ℝ)
    (ha : 4*bad ≤ a) (hb : 4*collision ≤ a) :
    a ≤ 2*(a-bad-collision) := by linarith

theorem payZero (x m : ℝ) : x^2 ≤ 2*((x-m)^2+m^2) := by
  nlinarith [sq_nonneg (x-2*m)]

theorem cell {ι : Type} (s : Finset ι) (x : ι → ℝ) (m : ℝ) (z : ℕ)
    (h : s.card ≤ z) :
    ∑ i ∈ s, (x i)^2 ≤ 2*((∑ i ∈ s, (x i-m)^2) + (z:ℝ)*m^2) := by
  have b : (s.card : ℝ) ≤ (z:ℝ) := Nat.cast_le.mpr h
  calc
    _ ≤ ∑ i ∈ s, 2*((x i-m)^2+m^2) :=
      Finset.sum_le_sum fun i _ => payZero (x i) m
    _ = 2*((∑ i ∈ s, (x i-m)^2) + (s.card:ℝ)*m^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right b (sq_nonneg m)]

theorem rowBudget (c e f x : ℝ)
    (lower : c ≤ x) (tail : e ≤ c/4) (rest : f ≤ c/4) :
    c/2 ≤ x-e-f := by linarith

theorem edgeBound (a b w : ℝ) (hw : 0 ≤ w) :
    2*w*a*b ≤ w*a^2 + w*b^2 := by
  nlinarith [mul_nonneg hw (sq_nonneg (a-b))]

theorem fourTerms (x y u v : ℝ) :
    (x-y)*(u-v) = x*u+y*v-x*v-y*u := by ring

theorem mix (x z : ℝ) :
    (x+z)^2-(x-z)^2 = 4*x*z := by ring

theorem readBack (d c j e : ℝ) (h : d = -j + c + e) :
    j = c - d + e := by linarith

#print axioms localFactor
#print axioms markBudget
#print axioms payZero
#print axioms cell
#print axioms rowBudget
#print axioms edgeBound
#print axioms fourTerms
#print axioms mix
#print axioms readBack

end BOC.HeightCosetGap
