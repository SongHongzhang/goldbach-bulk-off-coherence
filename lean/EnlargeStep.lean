import Mathlib

open Finset
namespace BOC.EnlargeStep

theorem extend {d a : ℕ} :
    d ∣ a * (d / Nat.gcd d a) := by
  have h := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right d a) (d / Nat.gcd d a)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)] at h

/-- A bounded enlargement of any starting step. All remaining conductors
have a large quotient after removal of their gcd with the final step. -/
theorem enlarge (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d)
    {M a : ℕ} (hM : 1 ≤ M) (ha : 0 < a) :
    ∃ D : ℕ, 0 < D ∧ a ∣ D ∧ D ≤ a*M^s.card ∧
      ∀ d ∈ s, d ∣ D ∨ M < d / Nat.gcd d D := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases he : ∀ d ∈ s, d ∣ a ∨ M < d / Nat.gcd d a
    · exact ⟨a, ha, dvd_refl a, Nat.le_mul_of_pos_right _ (by positivity), he⟩
    push Not at he
    obtain ⟨d,hd,_,hle⟩ := he
    let c := d / Nat.gcd d a
    have hc : 0 < c := Nat.div_pos (Nat.gcd_le_left _ (hs d hd)) (Nat.gcd_pos_of_pos_left _ (hs d hd))
    obtain ⟨D,hD,hdiv,hbound,hrest⟩ := ih (s.erase d) (erase_ssubset hd)
      (fun x hx => hs x (mem_of_mem_erase hx)) (show 0 < a*c by positivity)
    refine ⟨D,hD,(dvd_mul_right a c).trans hdiv, hbound.trans ?_, ?_⟩
    · have ec : s.card = (s.erase d).card+1 := (card_erase_add_one hd).symm
      conv_rhs => rw [ec, pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a hle)
    intro x hx
    by_cases hxd : x = d
    · subst x
      exact Or.inl (extend.trans hdiv)
    exact hrest x (mem_erase.mpr ⟨hxd,hx⟩)

/-- Divide a divisibility condition by the common part of the modulus and step. -/
theorem quotient {d D w : ℕ} (hd : 0 < d) (h : d ∣ D*w) :
    d / Nat.gcd d D ∣ w := by
  have hg := Nat.gcd_pos_of_pos_left D hd
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d D), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d D)]
  exact h

theorem gap {d D t i j u v B M : ℕ} (hd : 0 < d) (h : M < d / Nat.gcd d D)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ B) (hv' : v ≤ B)
    (hi : d ∣ u*(t+D*i)) (hj : d ∣ v*(t+D*j)) (hij : i < j) :
    M < B*B*(j-i) := by
  have hi' : d ∣ u*v*(t+D*i) := by rw [mul_right_comm]; exact dvd_mul_of_dvd_left hi _
  have hj' : d ∣ u*v*(t+D*j) := by rw [mul_assoc]; exact dvd_mul_of_dvd_right hj _
  have he : t+D*j = (t+D*i)+D*(j-i) := by
    rw [add_assoc, ← Nat.left_distrib, Nat.add_sub_of_le hij.le]
  rw [he, mul_add, Nat.dvd_add_right hi'] at hj'
  have he' : d ∣ D*(u*v*(j-i)) := by
    rw [mul_left_comm D (u*v)]
    exact hj'
  exact h.trans_le ((Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hu hv) (Nat.sub_pos_of_lt hij))
    (quotient hd he')).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hu' hv')))

end BOC.EnlargeStep
#print axioms BOC.EnlargeStep.extend
#print axioms BOC.EnlargeStep.enlarge
#print axioms BOC.EnlargeStep.quotient
#print axioms BOC.EnlargeStep.gap
