import Mathlib

namespace BOC.SharedRound

open Finset

theorem step (x a q : ℝ) :
    (1-q)*(x-q*a)^2 + q*(x+(1-q)*a)^2 =
    x^2 + q*(1-q)*a^2 := by ring

theorem pick (x y z q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1)
    (h : (1-q)*x + q*y ≤ z) : x ≤ z ∨ y ≤ z := by
  by_contra! h'
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h'.1.le),
    mul_nonneg hq (sub_nonneg.mpr h'.2.le)]

theorem energy {κ : Type*} (w : Finset κ) (x a : κ → ℝ)
    (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ j ∈ w, (x j-q*a j)^2) ≤ (∑ j ∈ w, (x j)^2) + ∑ j ∈ w, (a j)^2 ∨
    (∑ j ∈ w, (x j+(1-q)*a j)^2) ≤ (∑ j ∈ w, (x j)^2) + ∑ j ∈ w, (a j)^2 := by
  apply pick _ _ _ q hq hu
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [step]
  exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _)
    (by nlinarith [sq_nonneg q])) _

theorem share {ι κ : Type*} [DecidableEq ι] (s : Finset ι) (w : Finset κ)
    (a : ι → κ → ℝ) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1) :
    ∃ b : ι → ℝ, (∀ i, b i = 0 ∨ b i = 1) ∧
      (∑ j ∈ w, (∑ i ∈ s, (b i-q i)*a i j)^2) ≤
      ∑ i ∈ s, ∑ j ∈ w, (a i j)^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b, hb, he⟩ := ih
    let x := fun j => ∑ k ∈ s, (b k-q k)*a k j
    have newBit (r : ℝ) (hr : r = 0 ∨ r = 1) :
        ∀ k, Function.update b i r k = 0 ∨ Function.update b i r k = 1 := by
      intro k
      by_cases hk : k = i
      · subst k
        simpa using hr
      · simpa [Function.update_of_ne hk] using hb k
    have upd (r : ℝ) (j : κ) :
        ∑ k ∈ insert i s, (Function.update b i r k-q k)*a k j =
        x j + (r-q i)*a i j := by
      rw [sum_insert hi, Function.update_self, add_comm]
      apply congrArg (· + (r-q i)*a i j)
      exact sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (show k ≠ i from fun h => hi (h ▸ hk))]
    rw [sum_insert hi, add_comm (∑ j ∈ w, (a i j)^2)]
    rcases energy w x (a i) (q i) (hq i) (hu i) with h | h
    · refine ⟨Function.update b i 0, newBit 0 (Or.inl rfl), ?_⟩
      simp_rw [upd, zero_sub, neg_mul, ← sub_eq_add_neg]
      exact h.trans (add_le_add_left he _)
    · refine ⟨Function.update b i 1, newBit 1 (Or.inr rfl), ?_⟩
      simp_rw [upd]
      exact h.trans (add_le_add_left he _)

end BOC.SharedRound
#print axioms BOC.SharedRound.step
#print axioms BOC.SharedRound.pick
#print axioms BOC.SharedRound.energy
#print axioms BOC.SharedRound.share
