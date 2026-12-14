import Mathlib

noncomputable section
namespace BOC.CommonModel
open Finset
open scoped RealInnerProductSpace

theorem offDiag {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (x : ι → E) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫ ≤ δ) :
    ‖∑ i ∈ s, x i‖^2 ≤ (∑ i ∈ s, ‖x i‖^2) + (s.card : ℝ)^2 * δ := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hh (i : ι) (hi : i ∈ s) :
      ⟪x i, ∑ j ∈ s, x j⟫ ≤ ‖x i‖^2 + s.card * δ := by
    rw [inner_sum]
    calc
      _ ≤ ∑ j ∈ s, ((if j = i then ‖x i‖^2 else 0) + δ) := by
        apply sum_le_sum
        intro j hj
        by_cases hij : j = i
        · subst j
          simpa [real_inner_self_eq_norm_sq] using hd
        · simpa [hij] using h i hi j hj (Ne.symm hij)
      _ = _ := by simp [sum_add_distrib, hi]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem localFactor {p : ℝ} (hp : 1 < p) :
    (1-1/p)*(p/(p-1)-1)^2+1/p = p/(p-1)-1 := by
  have h : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  field_simp
  ring

theorem sample {x y d : ℝ} (hd : 0 < d) :
    (x+y)^2 ≤ 2/d*(d*x^2)+2*d*(y^2/d) := by
  field_simp
  nlinarith [sq_nonneg (x-y)]

theorem triple (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]

theorem compare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z w : E) :
    |⟪x, y⟫ - ⟪z, w⟫| ≤ ‖x-z‖*‖y‖ + ‖z‖*‖y-w‖ := by
  have h : ⟪x, y⟫ - ⟪z, w⟫ = ⟪x-z,y⟫ + ⟪z,y-w⟫ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [h]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

end BOC.CommonModel
#print axioms BOC.CommonModel.offDiag
#print axioms BOC.CommonModel.localFactor
#print axioms BOC.CommonModel.sample
#print axioms BOC.CommonModel.triple
#print axioms BOC.CommonModel.compare
