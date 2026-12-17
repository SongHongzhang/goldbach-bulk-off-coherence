import Mathlib

namespace BOC.HeightCoalTit

theorem exchange (a b : ℤ) : (a+1)-(b-1)-(a-b) = 2 := by ring

theorem block (t r u : ℕ) (h : u ≤ r) (ht : t ≤ u) :
    (t : ℤ) - (↑u - t) = 2*t - u ∧ u-t ≤ r := by omega

theorem rangeStep (p m t : ℕ) (_ht : t ≤ p+m) :
    ((t : ℤ) - ((p:ℤ)+m-t)) - (p-m) = 2*((t:ℤ)-p) := by omega

theorem positiveMass (b f : ℝ) :
    max (b-f) 0 = b - min b f := by
  rcases le_total b f with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]

theorem afterSwap (e c t : ℝ) (_hc : 0 < c) (k : ℤ)
    (h : t ≤ e+2*c*k) (g : e+2*c*(k-1) < t) :
    0 ≤ e+2*c*k-t ∧ e+2*c*k-t < 2*c := by constructor <;> linarith

theorem scale (b x n t v h : ℝ) (hx : x ≠ 0) (hn : n ≠ 0) (ht : t ≠ 0) :
    2 * (b*x/(n*t)) * (n*t*v/(2*x*h)) = b*v/h := by
  by_cases hh : h = 0
  · simp [hh]
  field_simp

#print axioms exchange
#print axioms block
#print axioms rangeStep
#print axioms positiveMass
#print axioms afterSwap
#print axioms scale

end BOC.HeightCoalTit
