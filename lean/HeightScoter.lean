import Mathlib

namespace BOC.HeightScoter

def loss (k s : ℝ) := max 0 (k-s)

theorem gap (k a : ℝ) :
    loss k a + loss k (a+2) - 2*loss k (a+1) =
    max 0 (1-|k-(a+1)|) := by
  unfold loss
  grind

theorem step (k s : ℝ) :
    loss k s - 1 ≤ loss k (s+1) ∧ loss k (s+1) ≤ loss k s := by
  unfold loss
  grind

theorem lower (x y u v c : ℝ) (a : 0 ≤ c) (b : 0 ≤ u) (d : 0 ≤ v)
    (h : u-c ≤ x) (g : v-c ≤ y) : max 0 (max (-x) (-y)) ≤ c := by
  grind

theorem trim (x y : ℝ) :
    let u := x-max 0 x
    let v := y-max 0 y
    (|u|+|v-u|+|v|)/2 = max 0 (max (-x) (-y)) := by
  dsimp
  grind

theorem oneSide (x t : ℝ) (a : 0 ≤ t) (b : t ≤ 1) :
    max 0 (max (-((1-t)*x)) (-(t*x))) = max (1-t) t * max 0 (-x) := by
  rw [max_mul_of_nonneg _ _ (le_max_left 0 (-x))]
  rcases le_total 0 (-x) with h | h
  · rw [max_eq_right h, mul_neg, mul_neg, max_eq_right]
    exact le_max_of_le_right (by nlinarith)
  · rw [max_eq_left h, mul_zero, mul_zero, max_self, max_eq_left]
    exact max_le (by nlinarith) (by nlinarith)

#print axioms gap
#print axioms step
#print axioms lower
#print axioms trim
#print axioms oneSide

end BOC.HeightScoter
