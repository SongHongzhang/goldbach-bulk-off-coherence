import Mathlib

namespace BOC.HeightSaker

theorem area (b s : ℕ) (h : s ≤ b) :
    2 * (∑ j ∈ Finset.range (b+1), max (0:ℤ) ((j:ℤ)-s)) =
      ((b:ℤ)-s)*((b:ℤ)-s+1) := by
  induction b, h using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero]
    · simp
    · intro j hj
      simp only [Finset.mem_range] at hj
      omega
  | succ b h ih =>
    rw [Finset.sum_range_succ, mul_add, ih, max_eq_right (by omega : (0:ℤ) ≤ ↑(b+1)-↑s)]
    push_cast
    ring

theorem tent (i j k : ℤ) :
    |max 0 (k-|i|) - max 0 (k-|i-j|)| ≤ |j| := by grind

theorem summation (e f x y : ℝ) :
    (e-f)*x = e*(x-y)+(e*y-f*x) := by ring

theorem discrepancy (x : ℝ) : -1 < (⌊x⌋:ℝ)-x ∧ (⌊x⌋:ℝ)-x ≤ 0 := by
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem envelope (u q s : ℝ) (hu : 0 ≤ u) (hq : u ≤ q) :
    u*s ≤ q*max 0 s := by
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 s) hu).trans
    (mul_le_mul_of_nonneg_right hq (le_max_left 0 s))

theorem peak (p q s e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hl : q*s-e ≤ p) (hh : p ≤ q*max 0 s+e) :
    |p-q*max 0 s| ≤ e := by
  rcases le_total 0 s with h|h
  · rw [max_eq_right h] at hh ⊢
    grind
  · rw [max_eq_left h, mul_zero] at hh ⊢
    grind

#print axioms area
#print axioms tent
#print axioms summation
#print axioms discrepancy
#print axioms envelope
#print axioms peak

end BOC.HeightSaker
