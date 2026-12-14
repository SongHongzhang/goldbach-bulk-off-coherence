import Mathlib

open Finset Real
noncomputable section
namespace BOC.MarkedTail

/-- Mark a prime in the divisor, then sum by the remaining prime set.
The condition p ∉ r keeps all divisors squarefree. -/
theorem mark {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (w l : ι → ℝ) (f : Finset ι → ℝ) :
    ∑ t ∈ A.powerset, ((∏ i ∈ t, w i) * f t) * ∑ i ∈ t, l i =
    ∑ r ∈ A.powerset, (∏ i ∈ r, w i) *
      ∑ p ∈ A \ r, (w p * l p) * f (insert p r) := by
  simp_rw [mul_sum]
  rw [sum_sigma' (σ := fun _ => ι), sum_sigma' (σ := fun _ => ι)]
  refine sum_bij' (fun u _ => ⟨u.1.erase u.2, u.2⟩)
    (fun u _ => ⟨insert u.2 u.1, u.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t,p⟩ ht
    simp only [mem_sigma, mem_powerset, mem_sdiff] at ht ⊢
    exact ⟨(erase_subset _ _).trans ht.1, ht.1 ht.2, notMem_erase _ _⟩
  · rintro ⟨r,p⟩ hr
    simp only [mem_sigma, mem_powerset, mem_sdiff] at hr ⊢
    exact ⟨insert_subset hr.2.1 hr.1, mem_insert_self _ _⟩
  · rintro ⟨t,p⟩ ht
    simp only [mem_sigma] at ht
    simp [insert_erase ht.2]
  · rintro ⟨r,p⟩ hr
    simp only [mem_sigma, mem_sdiff] at hr
    simp [erase_insert hr.2.2]
  · rintro ⟨t,p⟩ ht
    simp only [mem_sigma] at ht
    dsimp only
    rw [insert_erase ht.2, ← prod_erase_mul t w ht.2]
    ring

/-- The marked prime has at most a bounded local mass. When there is
enough mass above the cutoff, charge the entire row to the upper tail. -/
theorem rows {ι : Type*} (R : Finset ι) (w a b : ι → ℝ) {K C : ℝ}
    (hK : 0 < K) (hw : ∀ i ∈ R, 0 ≤ w i)
    (ha : ∀ i ∈ R, a i ≤ C) (hb : ∀ i ∈ R, K ≤ b i) (hC : 0 ≤ C) :
    ∑ i ∈ R, w i * a i ≤ C/K * ∑ i ∈ R, w i * b i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  rw [div_mul_eq_mul_div, le_div_iff₀ hK]
  exact (mul_le_mul_of_nonneg_right (ha i hi) hK.le).trans
    (mul_le_mul_of_nonneg_left (hb i hi) hC)

theorem top {ι : Type*} (P : Finset ι) (w a : ι → ℝ) {K C : ℝ}
    (hw : ∀ i ∈ P, 0 ≤ w i) (ha : ∀ i ∈ P, a i ≤ C)
    (hs : ∑ i ∈ P, w i ≤ K) (hC : 0 ≤ C) :
    ∑ i ∈ P, w i * a i ≤ K*C := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hs hC)
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hw i hi)

theorem budget {h K D U C : ℝ} (hh : 0 < h) (hK : 0 < K)
    (hb : h*D ≤ K*C+C/K*(h*U)) :
    D ≤ C*(K/h+U/K) := by
  apply (mul_le_mul_iff_right₀ hh).mp
  calc
    _ ≤ _ := hb
    _ = _ := by field_simp

/-- A relative estimate on one strip becomes a bound on a logarithmic change. -/
theorem logStep {T D r : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (h : D ≤ r*T) :
    log (T+D) - log T ≤ r := by
  rw [← log_div (by linarith : 0 < T+D).ne' hT.ne']
  refine (log_le_sub_one_of_pos (div_pos (by linarith) hT)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hT]
  linarith

end BOC.MarkedTail

#print axioms BOC.MarkedTail.mark
#print axioms BOC.MarkedTail.rows
#print axioms BOC.MarkedTail.top
#print axioms BOC.MarkedTail.budget
#print axioms BOC.MarkedTail.logStep
