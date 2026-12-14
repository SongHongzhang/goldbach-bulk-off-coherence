import EnlargeStep

open Finset
namespace BOC.ScaleCover

/-- Distinct moduli after reducing the pairs (e,u). -/
def moduli (E : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (E ×ˢ Icc 1 b).image fun p => p.1 / Nat.gcd p.1 p.2

theorem size (E : Finset ℕ) (b : ℕ) :
    (moduli E b).card ≤ E.card * b := by
  unfold moduli
  exact Finset.card_image_le.trans (by simp [Nat.card_Icc])

theorem lower {E : Finset ℕ} {b q : ℕ} (hE : ∀ e ∈ E, 0 < e)
    (hq : q ∈ moduli E b) :
    0 < q ∧ ∃ e ∈ E, ∃ u ∈ Icc 1 b, q = e / Nat.gcd e u ∧ e ≤ b*q := by
  obtain ⟨⟨e,u⟩, h, rfl⟩ := mem_image.mp hq
  obtain ⟨he, hu⟩ := mem_product.mp h
  have he0 := hE e he
  refine ⟨Nat.div_pos (Nat.gcd_le_left u he0) (Nat.gcd_pos_of_pos_left u he0),
    e, he, u, hu, rfl, ?_⟩
  change e ≤ b * (e / Nat.gcd e u)
  calc
    e = Nat.gcd e u * (e / Nat.gcd e u) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left e u)).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.gcd_le_right e (mem_Icc.mp hu).1).trans
      (mem_Icc.mp hu).2)

theorem covers_iff {E : Finset ℕ} {b m : ℕ} (hE : ∀ e ∈ E, 0 < e) :
    (∃ q ∈ moduli E b, q ∣ m) ↔ (∃ e ∈ E, ∃ u ∈ Icc 1 b, e ∣ m*u) := by
  constructor
  · rintro ⟨q, hq, hqm⟩
    obtain ⟨_,e,he,u,hu,rfl,_⟩ := lower hE hq
    refine ⟨e,he,u,hu,?_⟩
    rw [mul_comm]
    exact (BOC.EnlargeStep.extend (d := e) (a := u)).trans (mul_dvd_mul_left u hqm)
  · rintro ⟨e,he,u,hu,h⟩
    rw [mul_comm] at h
    exact ⟨e / Nat.gcd e u, mem_image.mpr ⟨(e,u),mem_product.mpr ⟨he,hu⟩,rfl⟩,
      BOC.EnlargeStep.quotient (hE e he) h⟩

theorem cover (E S : Finset ℕ) (b : ℕ) (hE : ∀ e ∈ E, 0 < e)
    (hS : ∀ m ∈ S, 0 < m ∧ ∃ e ∈ E, ∃ u ∈ Icc 1 b, e ∣ m*u) :
    ∃ Q : Finset ℕ, Q.card ≤ E.card * b ∧
      (∀ q ∈ Q, 0 < q ∧ ∃ e ∈ E, ∃ u ∈ Icc 1 b, q = e / Nat.gcd e u ∧ e ≤ b*q) ∧
      ∀ m ∈ S, 0 < m ∧ ∃ q ∈ Q, q ∣ m := by
  exact ⟨moduli E b, size E b, fun _ hq => lower hE hq, fun m hm =>
    ⟨(hS m hm).1, (covers_iff hE).mpr (hS m hm).2⟩⟩

end BOC.ScaleCover
#print axioms BOC.ScaleCover.size
#print axioms BOC.ScaleCover.lower
#print axioms BOC.ScaleCover.covers_iff
#print axioms BOC.ScaleCover.cover
