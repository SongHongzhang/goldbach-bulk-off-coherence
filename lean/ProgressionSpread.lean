import Mathlib

open Finset
namespace BOC.ProgressionSpread

/-- At least half of all subset products have size at most X. -/
theorem divisorPairs {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    (X : ℕ) (h : ∏ i, p i ≤ X^2) :
    2 ^ Fintype.card ι ≤ 2 *
      ((univ : Finset (Finset ι)).filter fun t => ∏ i ∈ t, p i ≤ X).card := by
  let f (t : Finset ι) : ℕ := if ∏ i ∈ t, p i ≤ X then 1 else 0
  have hf (t : Finset ι) : 1 ≤ f t + f tᶜ := by
    have he : (∏ i ∈ t, p i) * (∏ i ∈ tᶜ, p i) ≤ X*X := by
      rw [prod_mul_prod_compl, ← sq]
      exact h
    unfold f
    split
    · omega
    · rename_i ht
      have h' : ∏ i ∈ tᶜ, p i ≤ X := by
        by_contra! bad
        exact he.not_gt (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge ht) bad)
      simp [h']
  have hs : ∑ t : Finset ι, f tᶜ = ∑ t : Finset ι, f t :=
    Fintype.sum_equiv (show Finset ι ≃ Finset ι from
      ⟨fun t => tᶜ, fun t => tᶜ, fun t => compl_compl t, fun t => compl_compl t⟩) _ _ (fun _ => rfl)
  have hi := sum_le_sum (s := (univ : Finset (Finset ι))) (fun t _ => hf t)
  rw [sum_add_distrib, hs, ← two_mul] at hi
  simpa [f, ← sum_filter] using hi

theorem threshold {ι : Type*} (S : Finset ι) (f : ι → ℝ) (C : ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ((S.filter fun i => C ≤ f i).card : ℝ) * C ≤ ∑ i ∈ S, f i := by
  calc
    _ = ∑ _i ∈ S.filter (fun i => C ≤ f i), C := by simp
    _ ≤ ∑ i ∈ S.filter (fun i => C ≤ f i), f i :=
      sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => hf i hi)

/-- Transfer a bound to the entire central-minus-shift combination. -/
theorem combine {ι : Type*} (S : Finset ι) (w f g : ι → ℝ) {x y E : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (h : |x-y| ≤ E) (hf : ∀ i ∈ S, |f i - g i| ≤ E) :
    |(x - ∑ i ∈ S, w i * f i) - (y - ∑ i ∈ S, w i * g i)| ≤ 2*E := by
  have hh : |∑ i ∈ S, w i * (f i - g i)| ≤ E := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ S, w i * E := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
      _ = _ := by rw [← sum_mul, hs, one_mul]
  simp_rw [mul_sub, sum_sub_distrib] at hh
  rw [abs_le] at h hh ⊢
  constructor <;> linarith

end BOC.ProgressionSpread

#print axioms BOC.ProgressionSpread.divisorPairs
#print axioms BOC.ProgressionSpread.threshold
#print axioms BOC.ProgressionSpread.combine
