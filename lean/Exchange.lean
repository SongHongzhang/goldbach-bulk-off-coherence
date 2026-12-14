import Mathlib

namespace BOC.Exchange

theorem swap {c v w p q : ℝ} (hp : 0 < p) (hq : q ≤ p)
    (hq0 : 0 < q) (h : v ≤ w) (hkeep : (w-c)/p ≤ 0) :
    (v-c)/q ≤ (w-c)/p := by
  have hn : w-c ≤ 0 := by simpa using (div_le_iff₀ hp).mp hkeep
  apply (div_le_div_iff₀ hq0 hp).mpr
  exact (mul_le_mul_of_nonneg_right (show v-c ≤ w-c by linarith) hp.le).trans
    (mul_le_mul_of_nonpos_left hq hn)

theorem interval {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, w i * f i ≤ ∑ i ∈ s, w i * g i :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

open Finset

theorem optimal (P : Finset ℕ) (f : Finset ℕ → ℝ)
    (hex : ∀ S ⊆ P, ∀ p ∈ S, ∀ q ∈ P, q ∉ S → q < p →
      f S ≤ f (S.erase p) → f (insert q (S.erase p)) ≤ f S) :
    ∃ S ⊆ P, (∀ T ⊆ P, f S ≤ f T) ∧
      ∀ p ∈ S, ∀ q ∈ P, q < p → q ∈ S := by
  classical
  obtain ⟨U, hu, hmin⟩ := exists_min_image P.powerset f ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  let D := P.powerset.filter fun T => f T ≤ f U
  obtain ⟨S, hs, hm⟩ := exists_min_image D (fun T => ∑ i ∈ T, i)
    ⟨U, mem_filter.mpr ⟨hu, le_rfl⟩⟩
  obtain ⟨hs₁, hs₂⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hs₁
  have hbest : ∀ T ⊆ P, f S ≤ f T :=
    fun T ht => hs₂.trans (hmin T (mem_powerset.mpr ht))
  refine ⟨S, hsub, hbest, ?_⟩
  intro p hp q hq hlt
  by_contra hnot
  have he := (erase_subset p S).trans hsub
  have H := hex S hsub p hp q hq hnot hlt (hbest _ he)
  have hD : insert q (S.erase p) ∈ D :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq he), H.trans hs₂⟩
  have hle := hm _ hD
  have hq' : q ∉ S.erase p := fun h => hnot (mem_of_mem_erase h)
  rw [sum_insert hq'] at hle
  have hsum := add_sum_erase S (fun i => i) hp
  omega

end BOC.Exchange
#print axioms BOC.Exchange.swap
#print axioms BOC.Exchange.interval
#print axioms BOC.Exchange.optimal
