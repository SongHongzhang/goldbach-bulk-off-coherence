import EnlargeStep

open Finset
namespace BOC.ActiveLcm

theorem lcm_dvd_product (s : Finset ℕ) (m : ℕ) :
    s.lcm id ∣ m * ∏ d ∈ s, d / Nat.gcd d m := by
  refine Finset.lcm_dvd_iff.mpr ?_
  intro d hd
  exact (BOC.EnlargeStep.extend (d := d) (a := m)).trans
    (mul_dvd_mul_left m (Finset.dvd_prod_of_mem (fun x => x / Nat.gcd x m) hd))

theorem count_scale (N B e c : ℕ) (hc : 0 < c) (hB : c ≤ B) :
    #{m ∈ range N.succ | m ≠ 0 ∧ e ∣ m*c} ≤ N*B / e := by
  rw [← Nat.card_multiples']
  refine Finset.card_le_card_of_injOn (fun m => m*c) ?_ ?_
  · intro m hm
    obtain ⟨hm, h0, he⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul (Nat.le_of_lt_succ (mem_range.mp hm)) hB)),
      mul_ne_zero h0 hc.ne', he⟩
  · intro m _ n _ h
    exact Nat.eq_of_mul_eq_mul_right hc h

theorem count_scales (N B e : ℕ) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m ≠ 0 ∧ m ≤ N ∧ ∃ c, 0 < c ∧ c ≤ B ∧ e ∣ m*c) :
    S.card ≤ B * (N*B / e) := by
  let T := fun c : ℕ => {m ∈ range N.succ | m ≠ 0 ∧ e ∣ m*c}
  have hsub : S ⊆ (Icc 1 B).biUnion T := by
    intro m hm
    obtain ⟨hm0, hmN, c, hc, hB, he⟩ := hS m hm
    exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨hc, hB⟩, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hmN), hm0, he⟩⟩
  calc
    S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ Icc 1 B, (T c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Icc 1 B, N*B / e := Finset.sum_le_sum fun c hc =>
      count_scale N B e c (mem_Icc.mp hc).1 (mem_Icc.mp hc).2
    _ = _ := by simp [Nat.card_Icc]

theorem count_active (N M : ℕ) (s S : Finset ℕ) (hs : ∀ d ∈ s, 0 < d)
    (hS : ∀ m ∈ S, m ≠ 0 ∧ m ≤ N ∧ ∀ d ∈ s, d / Nat.gcd d m ≤ M) :
    S.card ≤ M^s.card * (N * M^s.card / s.lcm id) := by
  apply count_scales
  intro m hm
  obtain ⟨hm0, hmN, ha⟩ := hS m hm
  refine ⟨hm0, hmN, ∏ d ∈ s, d / Nat.gcd d m, ?_,
    Finset.prod_le_pow_card s _ M ha, lcm_dvd_product s m⟩
  exact Finset.prod_pos fun d hd => Nat.div_pos (Nat.gcd_le_left m (hs d hd))
    (Nat.gcd_pos_of_pos_left m (hs d hd))

end BOC.ActiveLcm
#print axioms BOC.ActiveLcm.lcm_dvd_product
#print axioms BOC.ActiveLcm.count_scale
#print axioms BOC.ActiveLcm.count_scales
#print axioms BOC.ActiveLcm.count_active
