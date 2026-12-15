import Mathlib

namespace BOC.DyadicRead

theorem project (s m k p r l : ℝ)
    (hp : p = s*m-r-l) (hl : l = s*k-r) : p = s*(m-k) := by
  rw [hp, hl]
  ring

theorem combine (d s m k c l ε : ℝ) (hl : l = c - s*(m-k) + ε) :
    d+(k-1)*s-l = d+(m-1)*s-c-ε := by
  rw [hl]
  ring

theorem cap (d h x : ℝ) :
    min d h + x ≤ d + x := add_le_add_left (min_le_left d h) x

theorem bridge (a b c : ℝ) (hb : 0 < b) (hc : 0 ≤ a-c) : 0 ≤ a/b-c/b := by
  rw [← sub_div]
  exact div_nonneg hc hb.le

theorem plusWindow (q y i : ℤ) (hy : 0 < y) (ht : y < q)
    (hi : 1 ≤ i) (hb : i ≤ q) :
    q < q+i+y ∧ q+i+y < 3*q ∧ (q+i+y = 2*q ↔ i = q-y) := by omega

theorem minusWindow (q y i : ℤ) (hy : 0 < y) (ht : y < q)
    (hi : 1 ≤ i) (hb : i ≤ q) :
    0 < q+i-y ∧ q+i-y < 2*q ∧ (q+i-y = q ↔ i = y) := by omega

theorem validIndices (q y : ℤ) (hy : 0 < y) (ht : y < q) :
    (1 ≤ q-y ∧ q-y ≤ q) ∧ (1 ≤ y ∧ y ≤ q) := by omega

theorem gap (c z : ℝ) (m : ℕ) (hz : 0 < z) (ht : z < 1) :
    c+z^(m+1) < c+z^m := by
  rw [pow_succ, add_lt_add_iff_left]
  exact mul_lt_of_lt_one_right (by positivity) ht

theorem test (b v : ℝ) (hb : 0 < b)
    (h : v = -b ∨ v = 0 ∨ v = b) : -b/2 ≤ v ↔ 0 ≤ v := by
  rcases h with h|h|h <;> constructor <;> intro a <;> linarith

open Finset

theorem slide (f : ℕ → ℝ) (q k : ℕ) :
    (∑ i ∈ range q, f (k+i)) - (∑ i ∈ range q, f i) =
      ∑ i ∈ range k, (f (q+i) - f i) := by
  have h := Finset.sum_range_add f k q
  rw [Nat.add_comm k q, Finset.sum_range_add f q k] at h
  rw [sum_sub_distrib]
  linarith

theorem singleJump (f : ℕ → ℝ) (q y : ℕ) (hy : 0 < y)
    (h : ∀ i < 2*y, i ≠ y-1 → f (q+i) = f i) :
    (∑ i ∈ range q, f (2*y+i)) - (∑ i ∈ range q, f i) =
      f (q+(y-1)) - f (y-1) := by
  rw [slide, sum_eq_single (y-1)]
  · intro i hi hne
    exact sub_eq_zero.mpr (h i (mem_range.mp hi) hne)
  · intro hn
    exact False.elim (hn (mem_range.mpr (by omega)))

end BOC.DyadicRead
#print axioms BOC.DyadicRead.project
#print axioms BOC.DyadicRead.combine
#print axioms BOC.DyadicRead.cap
#print axioms BOC.DyadicRead.bridge
#print axioms BOC.DyadicRead.plusWindow
#print axioms BOC.DyadicRead.minusWindow
#print axioms BOC.DyadicRead.validIndices
#print axioms BOC.DyadicRead.gap
#print axioms BOC.DyadicRead.test
#print axioms BOC.DyadicRead.slide
#print axioms BOC.DyadicRead.singleJump
