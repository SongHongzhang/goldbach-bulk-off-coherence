import Mathlib

namespace BOC.HeightSwift

open Finset

theorem oneBlock (y z l u n : ℕ) (hy : y ≤ u) (hz : l ≤ z)
    (gap : u^3 < l) (hyn : n < y^3) (hzn : z ≤ n) : False := by
  have hm : y^3 ≤ u^3 := Nat.pow_le_pow_left hy 3
  omega

theorem atMostOne {ι : Type*} [LinearOrder ι] (l u : ι → ℕ)
    (gap : ∀ i j, i < j → (u i)^3 < l j)
    (n : ℕ) (i j : ι) (hi : l i ≤ n ∧ n < (u i)^3)
    (hj : l j ≤ n ∧ n < (u j)^3) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((gap i j h).not_ge (le_trans hj.1 hi.2.le))
  · exact h
  · exact False.elim ((gap j i h).not_ge (le_trans hi.1 hj.2.le))

theorem shiftCount {ι : Type*} (s : Finset ι) (w : ι → ℕ)
    (h : Set.InjOn w ↑s) (a : ℕ) :
    (s.filter fun i => w i = a).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_filter] at hi hj
  exact h hi.1 hj.1 (hi.2.trans hj.2.symm)

theorem shiftCost {ι : Type*} (s : Finset ι) (w : ι → ℕ)
    (h : Set.InjOn w ↑s) (a : ℕ) (f : ι → ℝ) (u v : ℝ) (hv : 0 ≤ v)
    (hf : ∀ i ∈ s, f i ≤ u + if w i = a then v else 0) :
    ∑ i ∈ s, f i ≤ s.card*u + v := by
  calc
    _ ≤ ∑ i ∈ s, (u + if w i = a then v else 0) := sum_le_sum hf
    _ = s.card*u + ((s.filter fun i => w i = a).card : ℝ)*v := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := by
      have hc : ((s.filter fun i => w i = a).card : ℝ) ≤ 1 := by
        exact_mod_cast shiftCount s w h a
      gcongr
      exact mul_le_of_le_one_left hv hc

theorem threeRoots (w a : ℕ) (hw : 0 < w) (ha : 0 < a) (hne : w ≠ a) :
    (({0,w,a} : Finset ℕ).card = 3) := by
  simp [hw.ne, ha.ne, hne]

theorem reflected (s p q : ℕ) (h : p + q = s) :
    p ≤ s ∧ q ≤ s ∧ s-p = q ∧ s-q = p := by omega

theorem pairFloor {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b : ℝ)
    (h : s.card*b < ∑ i ∈ s, f i) : ∃ i ∈ s, b < f i := by
  by_contra! h'
  have hu := sum_le_sum h'
  rw [sum_const, nsmul_eq_mul] at hu
  exact (not_lt_of_ge hu) h

theorem sumBound (x y a b c t : ℝ)
    (h : x-y = a-b-c) (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t) :
    |x-y| ≤ 3*t := by
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

theorem commonResidue (m p q a b : ℤ) (hu : p ≡ a [ZMOD m])
    (hv : p + q ≡ b [ZMOD m]) : q ≡ b-a [ZMOD m] := by
  have h := hv.sub hu
  rw [add_sub_cancel_left] at h
  exact h

#print axioms oneBlock
#print axioms atMostOne
#print axioms shiftCount
#print axioms shiftCost
#print axioms threeRoots
#print axioms reflected
#print axioms pairFloor
#print axioms sumBound
#print axioms commonResidue

end BOC.HeightSwift
