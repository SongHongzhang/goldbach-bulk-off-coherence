import Mathlib

namespace BOC.HeightHarp

open Finset

theorem denominator (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) :
    |a / (1+b) - a| ≤ b := by
  rw [abs_le]
  have h : 0 < 1 + b := by positivity
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h]
    nlinarith [mul_le_mul_of_nonneg_right ha' hb]
  · rw [sub_le_iff_le_add, div_le_iff₀ h]
    nlinarith [mul_nonneg ha hb]

theorem alternating {ι : Type*} (S : Finset ι) (w e : ι → ℝ)
    (h : ∀ i ∈ S, w i * e i = |w i|) :
    ∑ i ∈ S, |w i| = ∑ i ∈ S, w i * e i :=
  sum_congr rfl fun i hi => (h i hi).symm

theorem linearError {ι : Type*} (S : Finset ι) (w a b : ι → ℝ) (δ : ℝ)
    (h : ∀ i ∈ S, |a i - b i| ≤ δ) :
    |(∑ i ∈ S, w i * a i) - ∑ i ∈ S, w i * b i| ≤ (∑ i ∈ S, |w i|) * δ := by
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem combine {ι : Type*} (S : Finset ι) (w a b : ι → ℝ) (δ u η : ℝ)
    (h : ∀ i ∈ S, |a i - b i| ≤ δ)
    (g : |(∑ i ∈ S, w i * b i) - u| ≤ η) :
    |(∑ i ∈ S, w i * a i) - u| ≤ (∑ i ∈ S, |w i|) * δ + η :=
  (abs_sub_le _ _ _).trans (add_le_add (linearError S w a b δ h) g)

theorem massProduct (x y : ℝ) (h : y ≠ 1) :
    (x-y)/(1-y) = 1 + (x-1)/(1-y) := by
  have h' : 1-y ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

theorem fixedCorrection (p r c z : ℝ) (hp : p = 0) (hc : c = -r) (hz : z = p+c+r) :
    z = 0 := by linarith

theorem separated (x y e : ℝ) (h : |x-y| ≤ e) (hx : 1 ≤ x) (he : e ≤ 1/4) :
    1/2 < y := by linarith [(abs_le.mp h).2]

theorem ambiguous (u a : ℝ) (hu : 1/2 < u) : 1/2 < |a-u| ∨ 1/2 < |a-(-u)| := by
  by_contra! h
  linarith [(abs_le.mp h.1).1, (abs_le.mp h.2).2]

theorem sufficient (x f g δ : ℝ) (h : |x-(f-g)| ≤ δ) (hx : 0 ≤ x) :
    g-δ ≤ f := by linarith [(abs_le.mp h).2]

#print axioms denominator
#print axioms alternating
#print axioms linearError
#print axioms combine
#print axioms massProduct
#print axioms fixedCorrection
#print axioms separated
#print axioms ambiguous
#print axioms sufficient

end BOC.HeightHarp
