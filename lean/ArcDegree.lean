import Mathlib

namespace BOC.ArcDegree
open Finset

theorem localProd {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    ∏ i ∈ s, (1 - p * f i) = 1 - p * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hz : f a * ∑ j ∈ s, f j = 0 := by
      rw [mul_sum]
      exact sum_eq_zero fun j hj =>
        h a (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    rw [prod_insert ha, sum_insert ha,
        ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))]
    linear_combination p^2 * hz

theorem regular {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (p : ℝ)
    (h : ∀ x ∈ t, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i x * f j x = 0)
    (h₁ : ∀ i ∈ s, ∑ x ∈ t, f i x = 1) :
    ∑ x ∈ t, ∏ i ∈ s, (1 - p * f i x) = (t.card : ℝ) - p * s.card := by
  calc
    _ = ∑ x ∈ t, (1 - p * ∑ i ∈ s, f i x) :=
      sum_congr rfl fun x hx => localProd s (fun i => f i x) p (h x hx)
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_comm (s := t) (t := s)]
      rw [sum_congr (s₁ := s) (s₂ := s) rfl h₁]
      simp

theorem exceptional {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (g : ι → κ → ℝ) (a : ι) (ha : a ∈ s)
    (h : ∀ i ∈ s, ∀ x ∈ t, |g i x| ≤ 1) :
    |∑ x ∈ t, ∏ i ∈ s, g i x| ≤ ∑ x ∈ t, |g a x| := by
  classical
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← mul_prod_erase _ _ ha, abs_mul, abs_prod]
  exact mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun i _ => abs_nonneg _)
    (fun i hi => h i (mem_of_mem_erase hi) x hx))

theorem degree {ι : Type*} (s : Finset ι) (w : ι → ℝ) {c b e : ℝ}
    (h : ∀ i ∈ s, |c * w i - b| ≤ e) :
    |c * (∑ i ∈ s, w i) - b * s.card| ≤ e * s.card := by
  calc
    _ = |∑ i ∈ s, (c * w i - b)| := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm b]
    _ ≤ ∑ _i ∈ s, e := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end BOC.ArcDegree
#print axioms BOC.ArcDegree.localProd
#print axioms BOC.ArcDegree.regular
#print axioms BOC.ArcDegree.exceptional
#print axioms BOC.ArcDegree.degree
