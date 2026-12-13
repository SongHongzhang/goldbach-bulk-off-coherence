import Mathlib

noncomputable section
namespace BOC.Distinct
open Finset
variable {ι : Type*} [DecidableEq ι]

def layer (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i

theorem point_one (w : ι → ℝ) (s : Finset ι) (k : ℕ) :
    (∑ i ∈ s, w i * layer w (s.erase i) k) = (k + 1 : ℝ) * layer w s (k+1) := by
  unfold layer
  simp_rw [mul_sum]
  have he : ∀ t ∈ s.powersetCard (k+1),
      (k + 1 : ℝ) * (∏ i ∈ t, w i) = ∑ _i ∈ t, ∏ j ∈ t, w j := by
    intro t ht
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]
    push_cast
    rfl
  rw [sum_congr rfl he, sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.1 a.2, a.1⟩)
    (fun b _ => ⟨b.2, b.1.erase b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    exact ⟨⟨insert_subset h.1 h.2.1.1, by rw [card_insert_of_notMem h.2.1.2, h.2.2]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨t,i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    exact ⟨h.1.1 h.2, ⟨(erase_subset i t).trans h.1.1, notMem_erase i t⟩,
      by rw [card_erase_of_mem h.2, h.1.2, Nat.add_sub_cancel]⟩
  · rintro ⟨i,t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp only [erase_insert h.2.1.2]
  · rintro ⟨t,i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨i,t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    exact (prod_insert h.2.1.2).symm

theorem mass_lower (w : ι → ℝ) (s : Finset ι) (k : ℕ) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ c)
    (hs : b + k * c ≤ ∑ i ∈ s, w i) :
    b ^ k ≤ (k.factorial : ℝ) * layer w s k := by
  induction k generalizing s with
  | zero => simp [layer]
  | succ k ih =>
    have h1 : b ≤ ∑ i ∈ s, w i := by
      exact le_trans (le_add_of_nonneg_right (by positivity)) hs
    calc
      b ^ (k+1) = b * b ^ k := pow_succ' _ _
      _ ≤ (∑ i ∈ s, w i) * b ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ∑ i ∈ s, w i * b ^ k := sum_mul _ _ _
      _ ≤ ∑ i ∈ s, w i * ((k.factorial : ℝ) * layer w (s.erase i) k) := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih (s.erase i)
          (fun j hj => hw j (mem_of_mem_erase hj)) ?_) (hw i hi).1
        rw [← sum_erase_add _ _ hi] at hs
        push_cast at hs
        linarith [(hw i hi).2]
      _ = (k.factorial : ℝ) * ∑ i ∈ s, w i * layer w (s.erase i) k := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = _ := by rw [point_one, Nat.factorial_succ]; push_cast; ring

end BOC.Distinct
#print axioms BOC.Distinct.point_one
#print axioms BOC.Distinct.mass_lower
