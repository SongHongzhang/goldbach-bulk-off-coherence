import Mathlib

namespace BOC.ThinPair

open Finset

noncomputable def semi (p q T : ℝ) : ℤ :=
  1 - (if p ≤ T then 1 else 0) - (if q ≤ T then 1 else 0)

theorem classify (p q T : ℝ) (h : T < q) :
    semi p q T = if T < p then 1 else 0 := by
  unfold semi
  rw [ite_eq_right (not_le.mpr h)]
  split_ifs <;> first | rfl | linarith

theorem larger (p q T : ℝ) (h : T^2 < p*q) (hp : 0 ≤ p) (ho : p ≤ q) :
    T < q := by
  by_contra! e
  nlinarith

theorem smaller (p q X : ℝ) (h : p*q ≤ X) (hp : 0 ≤ p) (ho : p ≤ q) :
    p^2 ≤ X := by nlinarith

theorem diagonal {ι : Type*} [DecidableEq ι] (s : Finset ι) (a c : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (a i * a j + if i = j then c i else 0)) =
    (∑ i ∈ s, a i)^2 + ∑ i ∈ s, c i := by
  simp_rw [sum_add_distrib, ← mul_sum]
  rw [← sum_mul, sq]
  congr 1
  exact sum_congr rfl fun i hi => by simp [hi]

theorem expand (u v e f : ℝ) :
    (u+e)*(v+f)-u*v = e*v+u*f+e*f := by ring

theorem transfer (ep ea eb : ℝ) (h : eb = ep - ea) :
    |eb| ≤ |ep| + |ea| := by rw [h]; exact abs_sub _ _

theorem erase {ι : Type*} (s : Finset ι) (u v e f : ι → ℝ) :
    ∑ i ∈ s, ((u i+e i)*(v i+f i)-u i*v i) =
    (∑ i ∈ s, e i*v i) + (∑ i ∈ s, u i*f i) + ∑ i ∈ s, e i*f i := by
  simp_rw [expand, sum_add_distrib]

theorem mark (k : ℕ) : 2^k = (2:ℕ) ↔ k = 1 := by
  constructor
  · intro e
    exact (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective
      (by simpa using e : (2:ℕ)^k = 2^1)
  · rintro rfl
    rfl

end BOC.ThinPair
#print axioms BOC.ThinPair.classify
#print axioms BOC.ThinPair.larger
#print axioms BOC.ThinPair.smaller
#print axioms BOC.ThinPair.diagonal
#print axioms BOC.ThinPair.expand
#print axioms BOC.ThinPair.transfer
#print axioms BOC.ThinPair.erase
#print axioms BOC.ThinPair.mark
