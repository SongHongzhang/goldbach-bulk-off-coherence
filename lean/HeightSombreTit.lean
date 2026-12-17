import Mathlib

namespace BOC.HeightSombreTit

theorem residual (w c s p q : ℝ) : w+(c-p)-(s-q)-(c-s) = w-(p-q) := by ring

theorem upper (w z r p q : ℝ) (e : z = w+r-(p-q)) (hq : 0 ≤ q) :
    w ≤ z-r+p := by linarith

theorem lower (v m r a c : ℝ) (_hm : 0 < m) (hr : v ≥ m*r)
    (ha : a ≤ m*c) : v-a ≥ m*(r-c) := by nlinarith

theorem exponent (x t : ℝ) (_ht : 0 < t) (h : t < 1/6) :
    1 < 3*(1/2-t) ∧ x*(1/2-t) = x/2-t*x := by
  constructor <;> linarith

theorem isolate (s z w p q : ℝ) (hz : z = w + s - (p-q)) (h : q ≤ p/2) :
    z-s ≤ w-p/2 := by linarith

theorem lift (p q d h k : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p ≤ d*h) (hf : q ≤ d*k) : |p-q| ≤ max (d*h) (d*k) := by
  rw [abs_le]
  constructor <;> linarith [le_max_left (d*h) (d*k), le_max_right (d*h) (d*k)]

#print axioms residual
#print axioms upper
#print axioms lower
#print axioms exponent
#print axioms isolate
#print axioms lift

end BOC.HeightSombreTit
