import Mathlib

namespace BOC.HeightBriar

open Finset

theorem exponent : 2 + 2*Real.sqrt 2 + 1 < 6 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem firstFactor (t : ℝ) (ht : 0 < t) :
    1 / (1 - Real.exp (-1/t)) ≤ 1+t := by
  have g := Real.add_one_le_exp (1/t)
  have a : 1 < Real.exp (1/t) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [neg_div,Real.exp_neg, ← one_div,one_sub_div (by linarith : Real.exp (1/t) ≠ 0)]
  rw [div_div_eq_mul_div,div_le_iff₀ (by linarith : 0 < Real.exp (1/t)-1)]
  have e : 1 ≤ (Real.exp (1/t)-1)*t := by
    rw [← div_le_iff₀ ht]
    linarith
  linarith

theorem weightedTail {ι : Type*} [Fintype ι] (c a : ι → ℝ) (B : ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i, 1 ≤ B * a i) :
    (∑ i, c i) ≤ B * ∑ i, a i*c i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hc i) (h i)

theorem cutoff (x : ℝ) (hx : 0 < x) :
    min 1 x ≤ Real.sqrt x := by
  rcases le_total x 1 with h|h
  · rw [min_eq_right h]
    nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg x]
  · rw [min_eq_left h]
    nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg x]

theorem signGap (a b c f U V : ℝ) (h : c = f-a+b)
    (ha : U ≤ a) (hb : b ≤ V) (hv : V ≤ U/2) :
    c ≤ f-U/2 := by linarith

theorem gain (h t u : ℝ) (hh : 0 < h) (ht : 0 < t)
    (hu : 0 < u) : h*t^6/u^2 / (h/t/u) = t^7/u := by field_simp

theorem precision (h t u : ℝ) (hu : 0 < u) (ht : 0 < t) :
    h*t^17 / (u*t^20) = h/(u*t^3) := by field_simp

#print axioms exponent
#print axioms firstFactor
#print axioms weightedTail
#print axioms cutoff
#print axioms signGap
#print axioms gain
#print axioms precision

end BOC.HeightBriar
