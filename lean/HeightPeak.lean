import Mathlib

namespace BOC.HeightPeak

open Finset Real

variable {ι : Type*}

theorem cut (s : Finset ι) (x w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, a i ≤ 1) :
    ∑ i ∈ s, w i * a i * x i ≤
    (∑ i ∈ s, w i * a i) / 2 + ∑ i ∈ s, w i * max (x i - 1/2) 0 := by
  rw [sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := hw i hi
  have u := ha i hi
  have v := hb i hi
  rcases le_total (x i - 1/2) 0 with e|e
  · rw [max_eq_right e]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h u) e]
  rw [max_eq_left e]
  nlinarith [mul_nonneg (mul_nonneg h (sub_nonneg.mpr v)) e]

theorem missing (s : Finset ι) (x : ι → ℝ) (h : ∀ i ∈ s, x i ≤ 1) :
    ∏ i ∈ s, (1-x i) ≤ exp (-(∑ i ∈ s, x i)) := by
  rw [← sum_neg_distrib, exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr (h i hi))
    (fun i _ => by linarith [add_one_le_exp (-x i)])

theorem upper (r : ℝ) :
    exp (-r) * ((r+1-log 2)/2) ≤ 1/4 := by
  have h := add_one_le_exp (r-log 2)
  rw [exp_sub, exp_log (by norm_num : (0:ℝ)<2)] at h
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  linarith

theorem attain : exp (-log 2) * ((log 2+1-log 2)/2) = 1/4 := by
  rw [exp_neg, exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem deficit (r x y : ℝ) (h : x + y ≤ (r + 1 - log 2)/2) :
    exp (-r) * x ≤ 1/4 - exp (-r) * y := by
  rw [le_sub_iff_add_le, ← mul_add]
  exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (upper r)

theorem floorErr (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (e : x - 1 ≤ y) (h : y ≤ x) :
    |y/x - 1| ≤ min 1 (1/x) := by
  rw [abs_of_nonpos (by rw [sub_nonpos]; exact (div_le_one hx).mpr h)]
  apply le_min
  · linarith [div_nonneg hy hx.le]
  rw [neg_sub, sub_le_iff_le_add, ← add_div, le_div_iff₀ hx]
  linarith

#print axioms cut
#print axioms missing
#print axioms upper
#print axioms attain
#print axioms deficit
#print axioms floorErr
end BOC.HeightPeak
