import Mathlib

namespace BOC.PlaceUnion
open Finset

def hit (m n : ℕ) : Prop := ∃ l : ℕ, l.Prime ∧ l^2 ≤ n ∧ l ∣ m

theorem detects {n m : ℕ} (hm : 1 < m) (h : m ≤ n) (hs : n < m^2) :
    hit m n ↔ ¬m.Prime := by
  constructor
  · rintro ⟨l, hl, hn, hd⟩ hp
    have he := (hp.eq_one_or_self_of_dvd l hd).resolve_left hl.ne_one
    subst l
    omega
  · intro hc
    exact ⟨m.minFac, Nat.minFac_prime (by omega),
      (Nat.minFac_sq_le_self (by omega) hc).trans h, Nat.minFac_dvd m⟩

theorem disjoint {l a b j : ℕ} (hl : l.Prime) (hne : l ≠ 2)
    (ha : l ∣ a) (hb : l ∣ b) (h : b = a + 2^j) : False := by
  rw [h] at hb
  have hd := (Nat.dvd_add_right ha).mp hb
  exact hne ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow hd))

def price (x y a b : ℝ) := max (x*a) (y*b)

theorem exchange (a b : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    price 1 2 a b - price 2 1 a b = b-a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [price]

theorem single (z x y a b : ℝ) (hz : 0 ≤ z) (hx : 0 ≤ x)
    (ha : 0 ≤ a) :
    max 0 (max (z*(x*a)) (z*(y*b))) = z*price x y a b := by
  rw [price, mul_max_of_nonneg _ _ hz, max_eq_right]
  exact le_max_of_le_left (by positivity)

theorem many {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, a i = 0 ∨ a i = 1) (hb : ∀ i ∈ s, b i = 0 ∨ b i = 1) :
    (∑ i ∈ s, price 1 2 (a i) (b i)) - (∑ i ∈ s, price 2 1 (a i) (b i)) =
      (∑ i ∈ s, (1-a i)) - (∑ i ∈ s, (1-b i)) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [exchange _ _ (ha i hi) (hb i hi)]
  ring

theorem twoColors {r s t : ℕ} (h : r+s+t=2) :
    (r=2 ∧ s=0 ∧ t=0) ∨ (r=0 ∧ s=2 ∧ t=0) ∨ (r=0 ∧ s=0 ∧ t=2) ∨
    (r=1 ∧ s=1 ∧ t=0) ∨ (r=1 ∧ s=0 ∧ t=1) ∨ (r=0 ∧ s=1 ∧ t=1) := by
  omega

theorem wire (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max (max |x-0| |y-0|) |x-y| = max x y := by
  rw [sub_zero, sub_zero, abs_of_nonneg hx, abs_of_nonneg hy, max_eq_left]
  rw [abs_le]
  constructor <;> linarith [le_max_left x y, le_max_right x y]

theorem finite {u v U V c : ℝ} (hu : 0 ≤ U-u) (hu' : U-u ≤ c)
    (hv : 0 ≤ V-v) (hv' : V-v ≤ c) :
    |(U-V)-(u-v)| ≤ c := by
  rw [abs_le]
  constructor <;> linarith

theorem merge {x y r t a b : ℝ} (h : x-y = r-t)
    (h' : a ≤ x-y-b) : a ≤ r-t-b := by linarith

end BOC.PlaceUnion
#print axioms BOC.PlaceUnion.detects
#print axioms BOC.PlaceUnion.disjoint
#print axioms BOC.PlaceUnion.exchange
#print axioms BOC.PlaceUnion.single
#print axioms BOC.PlaceUnion.many
#print axioms BOC.PlaceUnion.finite
#print axioms BOC.PlaceUnion.merge
