import Mathlib

namespace BOC.AxisOdd
open Finset

theorem multiplicity {k b : ℕ} (S : Finset ℕ) (hk : 0 < k) (hb : 1 ≤ b)
    (h : k < b ^ 3) (hp : ∀ r ∈ S, Nat.Prime r)
    (hl : ∀ r ∈ S, b ≤ r) (hd : ∀ r ∈ S, r ∣ k) : S.card ≤ 2 := by
  have he : ∏ p ∈ S, p ∣ k := prod_primes_dvd _ (fun r hr => (hp r hr).prime) hd
  by_contra! hc
  apply (not_le.mpr h)
  calc
    b ^ 3 ≤ b ^ S.card := Nat.pow_le_pow_right hb hc
    _ = ∏ _r ∈ S, b := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p := prod_le_prod hl
    _ ≤ k := Nat.le_of_dvd hk he

theorem nowrap {Q x y : ℤ} (h : Q ∣ x-y) (ha : |x-y| < Q) : x = y := by
  by_contra hn
  exact (not_le.mpr ha) (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn))
    (by rcases le_total 0 (x-y) with h'|h'
        · rwa [abs_of_nonneg h']
        · rw [abs_of_nonpos h']; exact dvd_neg.mpr h))

theorem oddOnly {u v Q : ℤ} {j : ℕ} (hv : Odd v) (hd : Q ∣ 2^j*u-v)
    (ha : |2^j*u-v| < Q) : j = 0 ∧ u = v := by
  have h := nowrap hd ha
  cases j with
  | zero => simpa using h
  | succ j =>
    obtain ⟨k,hk⟩ := hv
    rw [pow_succ', mul_assoc, hk] at h
    omega

theorem merge {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (g : α → β) (w : α → ℝ) (hg : ∀ i ∈ S, g i ∈ T)
    (hc : ∀ j ∈ T, (S.filter (fun i => g i = j)).card ≤ 2) :
    (∑ j ∈ T, (∑ i ∈ S with g i = j, w i)^2) ≤ 2 * ∑ i ∈ S, w i ^ 2 := by
  rw [← sum_fiberwise_of_maps_to hg (fun i => w i ^ 2), mul_sum]
  apply sum_le_sum
  intro j hj
  refine (sq_sum_le_card_mul_sum_sq (s := S.filter (fun i => g i = j)) (f := w)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  exact_mod_cast hc j hj

theorem normalize {M s A X : ℝ} (hm : 0 < M) (hs : 0 < s)
    (hx : X ≤ 2*(M*A)) : X/M^2/s ≤ 2*A/(s*M) := by
  field_simp
  nlinarith

#print axioms multiplicity
#print axioms nowrap
#print axioms oddOnly
#print axioms merge
#print axioms normalize

end BOC.AxisOdd
