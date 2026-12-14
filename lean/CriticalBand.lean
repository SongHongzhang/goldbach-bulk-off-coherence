import Mathlib

namespace BOC.CriticalBand

open Finset

noncomputable def band (l u x : ℝ) :=
  if l ≤ |x| ∧ |x| ≤ u then x else 0

theorem scalar {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hu : 0 < u) (hs : u ≤ 1/2) (x : ℝ) :
    |x - x^2 - band l u x| ≤
    2*l + u * x^2 + 4/u * (x^2 * (1-x)^2) := by
  have h0 : 0 ≤ 2*l := by positivity
  have h1 : 0 ≤ u*x^2 := by positivity
  have h2 : 0 ≤ x^2*(1-x)^2 := by positivity
  have h3 : 0 ≤ 4/u * (x^2*(1-x)^2) := by positivity
  have h4 : 4 ≤ 4/u := by
    rw [le_div_iff₀ hu]
    linarith
  unfold band
  split
  · next he =>
    have hx := le_trans he.2 hs
    have hy : 1/2 ≤ 1-x := by linarith [le_abs_self x]
    have ha : x^2 ≤ 4 * (x^2*(1-x)^2) := by
      have hb : 1 ≤ 4*(1-x)^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg x)]
    rw [show x-x^2-x = -(x^2) by ring, abs_neg, abs_of_nonneg (sq_nonneg x)]
    linarith [mul_le_mul_of_nonneg_right h4 h2]
  · next he =>
    rw [sub_zero, show x-x^2 = x*(1-x) by ring, abs_mul]
    by_cases h : |x| < l
    · have ht : |1-x| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [le_abs_self x, neg_le_abs x]
      nlinarith only [h, mul_le_mul_of_nonneg_left ht (abs_nonneg x), h1, h3]
    have hlarge : u < |x| := lt_of_not_ge fun h' => he ⟨le_of_not_gt h, h'⟩
    have hu' : u * (4/u) = 4 := by field_simp
    apply le_of_mul_le_mul_left _ hu
    rw [mul_add, ← mul_assoc u (4/u), hu']
    by_cases hx : 1/2 ≤ |x|
    · have hm : |x| ≤ 2*x^2 := by nlinarith [sq_abs x]
      have hprod := mul_le_mul_of_nonneg_right hm (abs_nonneg (1-x))
      have hy : 0 ≤ x^2 * (u - |1-x|)^2 := by positivity
      rw [sub_sq, sq_abs] at hy
      nlinarith only [mul_le_mul_of_nonneg_left hprod hu.le, hy, h2,
        mul_nonneg hu.le h0]
    · have hf : 1/2 ≤ |1-x| := by linarith [le_abs_self x, le_abs_self (1-x)]
      have hp : u ≤ 2*(|x| * |1-x|) := by
        nlinarith [mul_le_mul_of_nonneg_left hf (abs_nonneg x)]
      have hq := mul_le_mul_of_nonneg_right hp (mul_nonneg (abs_nonneg x) (abs_nonneg (1-x)))
      have heq : 2*(|x| * |1-x|)*(|x| * |1-x|) = 2*(x^2*(1-x)^2) := by
        rw [mul_assoc, ← sq, mul_pow, sq_abs, sq_abs]
      rw [heq] at hq
      linarith [mul_nonneg hu.le (add_nonneg h0 h1)]

theorem weighted {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hu : 0 < u) (hs : u ≤ 1/2) (hw : ∀ i ∈ s, 0 ≤ w i) :
    |∑ i ∈ s, w i * (x i - x i^2 - band l u (x i))| ≤
    2*l * (∑ i ∈ s, w i) + u * (∑ i ∈ s, w i * x i^2) +
      4/u * (∑ i ∈ s, w i * (x i^2 * (1-x i)^2)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  exact (mul_le_mul_of_nonneg_left (scalar hl hlu hu hs (x i)) (hw i hi)).trans
    (le_of_eq (by ring))

end BOC.CriticalBand
#print axioms BOC.CriticalBand.scalar
#print axioms BOC.CriticalBand.weighted
