import Mathlib

namespace BOC.HeightAvocet

open Finset

theorem remote (n u y : ℤ) (hn : 4 ≤ n) (hy : 0 ≤ y) (h : y ≤ n)
    (hu : 4*n ≤ u) (hv : u ≤ 12*n) : n < u-y ∧ u-y < n^3 := by
  have h₁ : 0 ≤ n^2-16 := by nlinarith
  have ht : 12*n < n^3 := by nlinarith [mul_nonneg (show 0 ≤ n by omega) h₁]
  omega

theorem eligible (j k h : ℝ) (hh : 0 < h) (hj : |j| ≤ 1/(2*h))
    (hk : |k-j| ≤ 1/(2*h)) : |k| ≤ 1/h := by
  calc
    _ = |k-j+j| := by ring_nf
    _ ≤ |k-j| + |j| := abs_add_le _ _
    _ ≤ 1/(2*h) + 1/(2*h) := add_le_add hk hj
    _ = _ := by field_simp; ring

theorem positive (u x m : ℝ) (h : |u-x| ≤ 1/4608)
    (hx : |x-m| ≤ 1/4608) : m-1/2304 ≤ u := by
  linarith [(abs_le.mp h).1, (abs_le.mp hx).1]

theorem negative (u x m t : ℝ) (h : m-1/2304 ≤ u)
    (hx : x ≤ m-1/2304-t) : t ≤ |u-x| := by
  exact le_trans (by linarith : t ≤ u-x) (le_abs_self _)

theorem hit (a b c d : ℝ) (h : c*(b-d) = 0) :
    a*b-c*d = (a-c)*b := by linarith

theorem testBound {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (b : ι → ℝ) (w : κ → ℝ) (v : κ → ι → ℝ) (e : ℝ)
    (h : ∀ j ∈ t, |∑ i ∈ s, b i * v j i| ≤ e) :
    |∑ i ∈ s, b i * (∑ j ∈ t, w j * v j i)| ≤ (∑ j ∈ t, |w j|)*e := by
  simp_rw [mul_sum]
  rw [sum_comm, sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun j hj => ?_
  simp_rw [mul_left_comm (b _) (w j)]
  rw [← mul_sum, abs_mul]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

theorem lowerError {ι : Type*} (s : Finset ι) (b f g : ι → ℝ)
    (h : ∀ i ∈ s, |b i| ≤ 1) :
    (∑ i ∈ s, b i * f i) - |∑ i ∈ s, b i * g i| ≤ ∑ i ∈ s, |f i-g i| := by
  calc
    _ ≤ (∑ i ∈ s, b i * f i) - ∑ i ∈ s, b i * g i :=
      sub_le_sub_left (le_abs_self _) _
    _ = ∑ i ∈ s, b i * (f i - g i) := by simp_rw [mul_sub, sum_sub_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (h i hi)

theorem gap (x y m t : ℝ) (hx : m-1/2304 ≤ x)
    (hy : y ≤ m-1/2304-t) : t ≤ x-y := by linarith

#print axioms remote
#print axioms eligible
#print axioms positive
#print axioms negative
#print axioms hit
#print axioms testBound
#print axioms lowerError
#print axioms gap

end BOC.HeightAvocet
