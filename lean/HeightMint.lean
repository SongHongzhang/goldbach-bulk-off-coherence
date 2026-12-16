import Mathlib

namespace BOC.HeightMint

open Finset

noncomputable def loss (p : ℝ) : ℝ := Real.log 2 - Real.log (1+1/p)

theorem twoPoint (p : ℝ) (hp : 0 < p) :
    loss p = Real.log (2*p/(p+1)) := by
  have hx : 2*p/(p+1) = 2/(1+1/p) := by field_simp
  rw [hx, Real.log_div (by norm_num) (by positivity), loss]

theorem logError (x : ℝ) (hx : 0 ≤ x) :
    |Real.log (1+x) - x| ≤ x^2 := by
  have h₀ := Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [Real.log_inv] at h₁
  have h₂ : (1+x)⁻¹ ≤ 1-x+x^2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [pow_nonneg hx 3]
  rw [abs_le]
  constructor <;> nlinarith

theorem difference (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    |loss p - loss q - (1/q - 1/p)| ≤ (1/p)^2 + (1/q)^2 := by
  unfold loss
  obtain ⟨a,b⟩ := abs_le.mp (logError (1/p) (by positivity))
  obtain ⟨c,d⟩ := abs_le.mp (logError (1/q) (by positivity))
  rw [abs_le]
  constructor <;> linarith

theorem inverseLabel (x y B : ℝ) (hb : B ≠ 0) (hy : y ≠ 0) :
    B*(1/y - 1/(B*y/(B-x*y))) = x := by
  field_simp
  ring

theorem avoid {ι : Type*} [DecidableEq ι] (s a b : Finset ι)
    (h : a.card + b.card < s.card) : ∃ i ∈ s, i ∉ a ∧ i ∉ b := by
  by_contra! hn
  have hs : s ⊆ a ∪ b := by
    intro i hi
    exact mem_union.mpr (or_iff_not_imp_left.mpr (hn i hi))
  exact h.not_ge ((card_le_card hs).trans (card_union_le a b))

theorem combine {ι : Type*} [Fintype ι] (x y : ι → ℝ) (A e : ℝ)
    (h : ∀ i, |A*x i - y i| ≤ e) :
    |A*(∑ i, x i) - ∑ i, y i| ≤ Fintype.card ι * e := by
  rw [mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum (s := univ) (fun i _ => h i))

theorem orientation (u f g : ℝ) (hf : f ≤ -1/3000) (hg : 1/2304-1/100000 ≤ g)
    (he : |u-(f-g)| ≤ 1/100000) : u < -1/1600 := by
  linarith [(abs_le.mp he).2]

#print axioms twoPoint
#print axioms logError
#print axioms difference
#print axioms inverseLabel
#print axioms avoid
#print axioms combine
#print axioms orientation

end BOC.HeightMint
