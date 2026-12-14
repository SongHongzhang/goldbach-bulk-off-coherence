import Mathlib

namespace BOC.LongWalk
open Finset

theorem excluded {L a j : ℕ} (ha : 0 < a) (hj : j < L)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i < L ∧ i % a = j % a ∧ i ≠ j) :
    S.card * a < L := by
  let U := insert j S
  have hu (i : ℕ) (hi : i ∈ U) : i < L ∧ i % a = j % a := by
    rcases mem_insert.mp hi with rfl | h
    · exact ⟨hj, rfl⟩
    exact ⟨(hs _ h).1, (hs _ h).2.1⟩
  have hinj : Set.InjOn (fun i : ℕ => i / a) U := by
    intro i hi k hk he
    change i / a = k / a at he
    have h := Nat.mod_add_div i a
    rw [(hu i hi).2, he, ← (hu k hk).2, Nat.mod_add_div] at h
    exact h.symm
  have hsub : U.image (fun i => i/a) ⊆ range ((L-1)/a + 1) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_sub_one_of_lt (hu i hi).1)))
  have hj' : j ∉ S := fun h => (hs _ h).2.2 rfl
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range, show U = insert j S from rfl,
      card_insert_of_notMem hj'] at hc
  have hq := (Nat.le_div_iff_mul_le ha).mp (Nat.le_of_succ_le_succ hc)
  omega

theorem localFactor {p : ℝ} (hp : 2 < p) :
    (2*p-1)/(p-1)^2 ≤ 2/(p-2) := by
  have hp' : 0 < p-1 := by linarith
  rw [div_le_div_iff₀ (by positivity : 0 < (p-1)^2) (by linarith)]
  nlinarith

theorem moment :
    41 * ((39:ℝ)/40)^278 < 36/1000 := by
  rw [show 278 = 139 * 2 from rfl, pow_mul]
  norm_num

set_option maxRecDepth 4096 in
theorem budget {d M R : ℝ} (hm : 131/100 - 1/1000 ≤ M)
    (he : M - R ≤ d + 280 * (1/1152 + 1/100000) + 1/1000)
    (hd : d ≤ 41 * (39/40)^278 + 1/1000) :
    102/100 < R := by
  have hd' : d ≤ 36/1000 + 1/1000 := hd.trans (add_le_add moment.le le_rfl)
  linarith only [hm, he, hd']

end BOC.LongWalk

#print axioms BOC.LongWalk.excluded
#print axioms BOC.LongWalk.localFactor
#print axioms BOC.LongWalk.moment
#print axioms BOC.LongWalk.budget
