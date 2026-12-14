import Mathlib

noncomputable section
namespace BOC.ShortGrid
open Finset

theorem paired {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x b : ι → ℂ) :
    (∑ i, (b i+x i)*(b (σ i)+x (σ i))) - (∑ i, b i*b (σ i)) =
      (∑ i, x i*x (σ i)) + (∑ i, x i*b (σ i)) + ∑ i, b i*x (σ i) := by
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem twist {q B β : ℝ} (hq : 0 < q) (hB : 0 < B) (h : q ≤ Real.sqrt B)
    (ha : |β| ≤ 2/(q * Real.sqrt B)) :
    q * (1+B*|β|) ≤ 3*Real.sqrt B := by
  have h1 := (le_div_iff₀ (by positivity : 0 < q * Real.sqrt B)).mp ha
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg B)
  rw [mul_assoc, mul_assoc, Real.mul_self_sqrt hB.le] at h2
  nlinarith

theorem split {t v u : ℝ} (h : t ≤ v + 3*u) :
    t/2 ≤ v ∨ t/6 ≤ u := by
  by_contra! hh
  linarith

theorem weighted {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (x i*y i))^2 ≤
    (∑ i ∈ s, w i * (x i)^2) * ∑ i ∈ s, w i * (y i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)*x i)
    (fun i => Real.sqrt (w i)*y i)
  have he (a b : ι → ℝ) :
      (∑ i ∈ s, Real.sqrt (w i)*a i * (Real.sqrt (w i)*b i)) =
        ∑ i ∈ s, w i * (a i*b i) := by
    apply sum_congr rfl
    intro i hi
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi)]
  simp only [sq] at h ⊢
  rwa [he x y, he x x, he y y] at h

theorem moment {ι : Type*} (s : Finset ι) (f : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (M : ℝ) (hm : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ∑ i ∈ s, w i*‖f i‖^2 ≤ M*∑ i ∈ s, w i*‖f i‖ := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sq, mul_left_comm M]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hm i hi) (norm_nonneg _)) (hw i hi)

theorem factor {p : ℝ} (hp : 2 < p) :
    (1/(p*(p-2)))/(1+1/(p*(p-2))) = 1/(p-1)^2 := by
  have h : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  have h2 : 0 < p-2 := by linarith
  field_simp
  ring

end BOC.ShortGrid
#print axioms BOC.ShortGrid.paired
#print axioms BOC.ShortGrid.twist
#print axioms BOC.ShortGrid.split
#print axioms BOC.ShortGrid.weighted
#print axioms BOC.ShortGrid.moment
#print axioms BOC.ShortGrid.factor
