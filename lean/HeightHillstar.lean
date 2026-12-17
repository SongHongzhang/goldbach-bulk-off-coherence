import Mathlib

namespace BOC.HeightHillstar

theorem select (u : ℤ) (hu : u = 0 ∨ u = 1) (s b k : ℤ)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hk : s ≤ k) (h : u*b=0) :
    (2*u-1)*(b-s) ≤ k := by
  rcases hu with rfl|rfl <;> simp at h ⊢ <;> omega

theorem inside (s b k : ℤ) (hs : s ≤ k) (hb : 3*k ≤ b) :
    2*k ≤ b-s := by omega

theorem donor (s b k : ℤ) (hs : s ≤ k) (hb : 3*k ≤ b) :
    k ≤ b-s-k := by omega

theorem loss (a b x y : ℝ) (h : |a-x| ≤ y) (g : |b| ≤ y) :
    |a-b-x| ≤ 2*y := by grind

theorem sortedGap (a b c d : ℝ) (h : a ≤ b) (g : c ≤ d) :
    a-d ≤ b-c := by linarith

theorem density (p t u : ℝ) (h : p=t+u) :
    p/2-t/2=u/2 := by linarith

#print axioms select
#print axioms inside
#print axioms donor
#print axioms loss
#print axioms sortedGap
#print axioms density

end BOC.HeightHillstar
