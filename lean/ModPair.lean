import Mathlib

noncomputable section
namespace BOC.ModPair
open Finset

theorem expand {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x : ι → ℂ) (b : ℂ) :
    (∑ i, (b + x i) * (b + x (σ i))) =
      (Fintype.card ι : ℂ) * b^2 + 2*b*(∑ i, x i) + ∑ i, x i * x (σ i) := by
  have h := Equiv.sum_comp σ x
  simp_rw [show ∀ i, (b + x i) * (b + x (σ i)) =
    b^2 + b*x i + b*x (σ i) + x i*x (σ i) from fun i => by ring]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h,
    sum_const, card_univ, nsmul_eq_mul]
  ring

theorem corr {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x : ι → ℂ) :
    ‖∑ i, x i * x (σ i)‖ ≤ ∑ i, ‖x i‖^2 := by
  calc
    _ ≤ ∑ i, ‖x i * x (σ i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (‖x i‖^2 + ‖x (σ i)‖^2)/2 := by
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      nlinarith [sq_nonneg (‖x i‖ - ‖x (σ i)‖)]
    _ = _ := by
      rw [← sum_div, sum_add_distrib, Equiv.sum_comp σ (fun i => ‖x i‖^2)]
      ring

theorem localShift {p : ℝ} (hp : 2 < p) :
    p*(p-2)/(p-1)^2 = 1 - 1/(p-1)^2 := by
  have : 0 < p-1 := by linarith
  field_simp
  ring

theorem block {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∀ i ∈ s, w i ≤ 1)
    {c U : ℝ} (hc : c ≤ U) (hu : ∀ i ∈ s, x i ≤ U) :
    (∑ i ∈ s, w i * x i) - c*(∑ i ∈ s, w i) ≤
      (s.filter fun i => c ≤ x i).card * (U-c) := by
  classical
  rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro i hi
  rw [mul_comm c, ← mul_sub]
  split
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub (hu i hi) (le_refl c)) (hw i hi)).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hc) (hw' i hi))
  · rename_i h
    exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (sub_nonpos.mpr (le_of_not_ge h))

theorem density {a b t m g : ℝ} (h : t < b) (hm : 0 < m)
    (h1 : (a-t)*m ≤ g*(b-t)) : (a-t)/(b-t) ≤ g/m := by
  exact (div_le_div_iff₀ (sub_pos.mpr h) hm).mpr h1

end BOC.ModPair
#print axioms BOC.ModPair.expand
#print axioms BOC.ModPair.corr
#print axioms BOC.ModPair.localShift
#print axioms BOC.ModPair.block
#print axioms BOC.ModPair.density
