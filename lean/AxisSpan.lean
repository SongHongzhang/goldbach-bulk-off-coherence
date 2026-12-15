import Mathlib

namespace BOC.AxisSpan
open Finset

variable {ι G : Type*} [AddCommGroup G]

def rows (v : ι → G) (s : Finset ι) : Submodule ℤ G :=
  Submodule.span ℤ (v '' (s : Set ι))

theorem basic (v : ι → G) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    v i ∈ rows v s := Submodule.subset_span ⟨i, hi, rfl⟩

theorem includeRows (v : ι → G) {s t : Finset ι} (h : ∀ i ∈ s, v i ∈ rows v t) :
    rows v s ≤ rows v t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

theorem remove [DecidableEq ι] (v : ι → G) {s a b : Finset ι} {i : ι}
    (ha : a ⊆ s) (hb : b ⊆ s) (hi : i ∈ a) (hn : i ∉ b)
    (he : ∑ j ∈ a, v j = ∑ j ∈ b, v j) :
    rows v s ≤ rows v (s.erase i) := by
  apply includeRows
  intro j hj
  by_cases h : j = i
  · subst j
    let L := rows v (s.erase i)
    have h₁ : ∑ k ∈ a.erase i, v k ∈ L := by
      apply L.sum_mem
      exact fun k hk => basic v (erase_subset_erase i ha hk)
    have h₂ : ∑ k ∈ b, v k ∈ L := by
      apply L.sum_mem
      intro k hk
      exact basic v (mem_erase.mpr ⟨fun e => hn (e ▸ hk), hb hk⟩)
    have e : v i = ∑ k ∈ b, v k - ∑ k ∈ a.erase i, v k := by
      rw [← he, eq_sub_iff_add_eq, add_comm]
      exact sum_erase_add _ _ hi
    rw [e]
    exact L.sub_mem h₂ h₁
  · exact basic v (mem_erase.mpr ⟨h,hj⟩)

theorem generators (v : ι → G) (s : Finset ι) :
    ∃ t ⊆ s, rows v s ≤ rows v t ∧
      Set.InjOn (fun a : Finset ι => ∑ j ∈ a, v j) (t.powerset : Set (Finset ι)) := by
  classical
  let B := s.powerset.filter (fun u => rows v s ≤ rows v u)
  have hs : s ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),le_rfl⟩
  obtain ⟨t, ht, hmin⟩ := exists_min_image B card ⟨s,hs⟩
  obtain ⟨hts, ht'⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hts
  refine ⟨t,hsub,ht',?_⟩
  have aux : ∀ a b : Finset ι, a ⊆ t → b ⊆ t →
      (∑ j ∈ a, v j) = (∑ j ∈ b, v j) → a ⊆ b := by
    intro a b ha hb e i hi
    by_contra hn
    have hlt := card_erase_lt_of_mem (ha hi)
    apply (not_le_of_gt hlt)
    exact hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i t).trans hsub),
      ht'.trans (remove v ha hb hi hn e)⟩)
  intro a ha b hb he
  have h₁ := mem_powerset.mp ha
  have h₂ := mem_powerset.mp hb
  exact Subset.antisymm (aux a b h₁ h₂ he) (aux b a h₂ h₁ he.symm)

theorem box (v : ι → G) (t : Finset ι) (B : Finset G)
    (h : Set.InjOn (fun a : Finset ι => ∑ j ∈ a, v j) (t.powerset : Set (Finset ι)))
    (hb : ∀ a ⊆ t, ∑ j ∈ a, v j ∈ B) :
    2^t.card ≤ B.card := by
  rw [← card_powerset]
  exact card_le_card_of_injOn _ (fun a ha => hb a (mem_powerset.mp ha)) h

theorem lift (T : G →ₗ[ℤ] G) (h : ∀ x, T (T x) = 0) :
    Function.LeftInverse (fun x => x - T x) (fun x => x + T x) := by
  intro x
  simp [map_add, h]

end BOC.AxisSpan
#print axioms BOC.AxisSpan.basic
#print axioms BOC.AxisSpan.includeRows
#print axioms BOC.AxisSpan.remove
#print axioms BOC.AxisSpan.generators
#print axioms BOC.AxisSpan.box
#print axioms BOC.AxisSpan.lift
