import Mathlib

namespace BOC.HeightGale

open Finset

theorem nonzeroSum {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι)
    (a : ι → ℝ) (e : ℝ) (hz : a z = 1) (h : ∑ i, a i ≤ 1 + e) :
    ∑ i ∈ univ.erase z, a i ≤ e := by
  have hs := sum_erase_add _ a (mem_univ z)
  linarith

theorem scale (m t W : ℝ) (hm : 0 < m) (ht : 0 < t) (hw : 0 < W) :
    m*t / (W * (1 / (12*m*(W/(m^2*t^4))))) = 12/t^3 := by
  field_simp

theorem splitClasses (r : ℝ) (hr : r ≠ 0) (x y : ℝ) :
    r * (2/(2*r)*(x-y)) = x-y := by field_simp

theorem sumLower {ι : Type*} [Fintype ι] (a b : ι → ℝ) (e : ℝ)
    (h : ∀ i, (1-e)*a i ≤ b i) :
    (1-e)*(∑ i, a i) ≤ ∑ i, b i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => h i

theorem discard {ι : Type*} [Fintype ι] (bad : Finset ι) (S D : ι → ℝ)
    (U : ℝ) (hd : ∀ i, 0 ≤ D i) (hs : ∀ i, S i ≤ U)
    (h : ∀ i, i ∉ bad → S i ≤ D i) :
    ∑ i, S i ≤ (∑ i, D i) + bad.card * U := by
  classical
  have aux : ∀ i, S i ≤ D i + if i ∈ bad then U else 0 := by
    intro i
    split
    · exact (hs i).trans (le_add_of_nonneg_left (hd i))
    · simpa using h i (by assumption)
  refine (sum_le_sum (s := univ) (fun i _ => aux i)).trans ?_
  rw [sum_add_distrib, ← sum_filter]
  simp

theorem select {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → ℝ) (b : ℝ)
    (h : Fintype.card ι * b ≤ ∑ i, D i) : ∃ i, b ≤ D i := by
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => hn i)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  exact h.not_gt hh

#print axioms nonzeroSum
#print axioms scale
#print axioms splitClasses
#print axioms sumLower
#print axioms discard
#print axioms select

end BOC.HeightGale
