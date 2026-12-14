import Mathlib

noncomputable section
namespace BOC.ClassStep
open Finset

theorem fibers {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (M : ℕ) (hf : ∀ j, #{i | f i = j} ≤ M)
    (u : κ → ℝ) (hu : ∀ j, 0 ≤ u j) :
    (∑ i, u (f i)) ≤ M * ∑ j, u j := by
  calc
    _ = ∑ j, ∑ i ∈ univ.filter (fun i => f i = j), u j := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf j) (hu j)

theorem matrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (M : ℕ) (hf : ∀ j, #{i | f i = j} ≤ M)
    (x : ι → ℂ) (y : κ → ℂ) :
    ‖∑ i, x i*y (f i)‖^2 ≤ (∑ i, ‖x i‖^2)*(M * ∑ j, ‖y j‖^2) := by
  calc
    _ ≤ (∑ i, ‖x i‖*‖y (f i)‖)^2 := by
      gcongr
      simpa only [norm_mul] using norm_sum_le univ (fun i => x i*y (f i))
    _ ≤ (∑ i, ‖x i‖^2)*(∑ i, ‖y (f i)‖^2) :=
      sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y (f i)‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left (fibers f M hf (fun j => ‖y j‖^2)
      (fun j => sq_nonneg _)) (by positivity)

theorem patch {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (x : κ → ι → ℝ) (E : ℝ)
    (hx : ∀ j, ∑ i, x j i ^ 2 ≤ E) :
    ∑ i, x (f i) i ^ 2 ≤ Fintype.card κ * E := by
  calc
    _ ≤ ∑ i, ∑ j, x j i ^ 2 := by
      apply sum_le_sum
      intro i _
      exact single_le_sum (f := fun j => x j i ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ (f i))
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum (s := (univ : Finset κ)) (fun j _ => hx j)

theorem expand {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b x y : V) :
    P (a-b-x) (a-b-y) - P (a-b) (a-b) =
      P x y - P x a - P a y + P x b + P b y := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

theorem transfer {f g j c E : ℝ} (hf : -1/1152 ≤ f) (hd : |f-g| ≤ E)
    (hj : c-E ≤ j-g) (hc : 2*E ≤ c) : -1/1152 ≤ j := by
  linarith [(abs_le.mp hd).2]

end BOC.ClassStep
#print axioms BOC.ClassStep.fibers
#print axioms BOC.ClassStep.matrix
#print axioms BOC.ClassStep.patch
#print axioms BOC.ClassStep.expand
#print axioms BOC.ClassStep.transfer
