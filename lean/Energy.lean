import Mathlib

namespace BOC

open Finset

variable {ι : Type*} (s : Finset ι) (u v b c : ι → ℝ)

theorem reflection (h : ∀ i ∈ s, b i + c i = u i + v i) :
    (∑ i ∈ s, (b i ^ 2 + c i ^ 2)) - (∑ i ∈ s, (u i ^ 2 + v i ^ 2))
      = 2 * ((∑ i ∈ s, u i * v i) - (∑ i ∈ s, b i * c i)) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he := congrArg (fun t : ℝ => t ^ 2) (h i hi)
  linarith

theorem centered (H : ℝ) (mass : ∑ i ∈ s, b i = ∑ i ∈ s, u i) :
    ∑ i ∈ s, (b i - H)^2 =
    (∑ i ∈ s, (u i - H)^2) + ((∑ i ∈ s, b i^2) - (∑ i ∈ s, u i^2)) := by
  have h : (∑ i ∈ s, (b i - H)^2) = (∑ i ∈ s, (u i - H)^2) +
      ((∑ i ∈ s, b i^2) - (∑ i ∈ s, u i^2)) -
      2 * H * ((∑ i ∈ s, b i) - (∑ i ∈ s, u i)) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rwa [mass, sub_self, mul_zero, sub_zero] at h

theorem onPairs (H E : ℝ) (hu : ∑ i ∈ s, (u i - H)^2 ≤ E)
    (hv : ∑ i ∈ s, (v i - H)^2 ≤ E) :
    |(∑ i ∈ s, u i * v i) - (s.card:ℝ) * H^2| ≤
      2 * |H| * Real.sqrt (s.card * E) + E := by
  have hsum (f : ι → ℝ) (hf : ∑ i ∈ s, (f i - H)^2 ≤ E) :
      |∑ i ∈ s, (f i - H)| ≤ Real.sqrt (s.card * E) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => f i - H)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  have huv : |∑ i ∈ s, ((u i-H)*(v i-H))| ≤ E := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h : (∑ i ∈ s, 2 * |(u i-H)*(v i-H)|) ≤
        ∑ i ∈ s, ((u i-H)^2+(v i-H)^2) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      nlinarith [sq_nonneg (|u i-H| - |v i-H|), sq_abs (u i-H), sq_abs (v i-H)]
    rw [← mul_sum, sum_add_distrib] at h
    linarith
  have dec : (∑ i ∈ s, u i * v i) - (s.card:ℝ) * H^2 =
      H * (∑ i ∈ s, (u i-H)) + H * (∑ i ∈ s, (v i-H)) +
        ∑ i ∈ s, ((u i-H)*(v i-H)) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, mul_sum, mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [dec]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) huv) ?_)
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hsum u hu) (abs_nonneg H)
  have h₂ := mul_le_mul_of_nonneg_left (hsum v hv) (abs_nonneg H)
  linarith

end BOC
#print axioms BOC.reflection
#print axioms BOC.centered
#print axioms BOC.onPairs
