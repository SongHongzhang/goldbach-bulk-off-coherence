import Mathlib

namespace BOC.OrbitTransfer
open Finset

theorem index {M D : ℕ} [NeZero M] [NeZero D] (hd : M ∣ D) :
    Nat.card (ZMod.unitsMap hd).ker * M.totient = D.totient := by
  have h := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hd)
  rw [Nat.card_eq_fintype_card (α := (ZMod M)ˣ), Nat.card_eq_fintype_card (α := (ZMod D)ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at h
  exact h

theorem keep {d M t r : ℕ} (hd : d / Nat.gcd d t ∣ M) :
    ((1 + M*r)*t : ℕ) ≡ t [MOD d] := by
  have hp : d ∣ d / Nat.gcd d t * t := by
    have h := Nat.mul_dvd_mul_left (d / Nat.gcd d t) (Nat.gcd_dvd_right d t)
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left d t)] at h
  have hq : d ∣ M*r*t := by
    rw [mul_right_comm]
    exact (hp.trans (Nat.mul_dvd_mul_right hd t)).trans (dvd_mul_right _ _)
  rw [add_mul, one_mul, Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hq,
    add_zero, Nat.mod_mod]

theorem many {ι : Type*} (G S : Finset ι) (e : ι → ℝ) {a : ℝ}
    (hs : S ⊆ G) (he : ∀ i ∈ G, 0 ≤ e i) (ha : 0 < a)
    (h : 2 * ∑ i ∈ G, e i ≤ S.card * a) :
    S.card ≤ 2 * (S.filter fun i => e i ≤ a).card := by
  classical
  let B := S.filter fun i => ¬e i ≤ a
  have hb : (B.card : ℝ)*a ≤ ∑ i ∈ G, e i := by
    calc
      _ = ∑ _i ∈ B, a := by simp
      _ ≤ ∑ i ∈ B, e i := sum_le_sum fun i hi =>
        (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset _ S).trans hs)
        (fun i hi _ => he i hi)
  have hr : (2:ℝ) * B.card ≤ S.card := by
    apply le_of_mul_le_mul_right _ ha
    linarith
  have hn : 2 * B.card ≤ S.card := by exact_mod_cast hr
  have hc := card_filter_add_card_filter_not (s := S) (fun i => e i ≤ a)
  dsimp [B] at hn
  omega

end BOC.OrbitTransfer

#print axioms BOC.OrbitTransfer.index
#print axioms BOC.OrbitTransfer.keep
#print axioms BOC.OrbitTransfer.many
