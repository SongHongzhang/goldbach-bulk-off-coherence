import Mathlib

namespace BOC.HeightCachalote


theorem doubled (x y : ℝ) : (x-y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x+y)]

theorem support (n e a c : ℝ) (hc : 400*c ≤ a) (ha : 0 < a)
    (h : n/2*a ≤ 25*e*a+100*c*n) (hn : 0 ≤ n) :
    n ≤ 100*e := by
  apply le_of_mul_le_mul_right _ ha
  nlinarith [mul_le_mul_of_nonneg_right hc hn]

theorem leftover (v f g : ℝ) (h : v ≤ f+g) (hf : f ≤ 100*g) : v ≤ 101*g := by
  linarith

theorem unflipped (a b x y r : ℝ) :
    (a+b)*x - ((a*x+b*y+r) + b*(x-y)) = -r := by ring

theorem secondSide (a b x y r : ℝ) :
    (a+b)*y - ((a*x+b*y+r) - a*(x-y)) = -r := by ring

theorem productCost (t a m : ℝ) (ht : 0 ≤ t)
    (h : t ≤ a*m) : t^2 ≤ a^2*m^2 := by
  nlinarith [sq_le_sq' (show -(a*m) ≤ t by linarith) h, mul_pow a m 2]

theorem highTail (l r k c : ℝ)
    (h : r*l ≤ k*l+(r-k)*l/2+c) : (r-k)*l ≤ 2*c := by linarith

theorem capacity (m n r f g e z : ℝ) (hm : m-r ≤ 13*e)
    (hr : r-(n-f-g) ≤ z) (hf : m-f ≤ 13*e+z) (hg : m-g ≤ 13*e+z)
    (heq : m = max f g) :
    3*m ≤ n+26*e+2*z := by
  rcases le_total f g with h|h
  · rw [max_eq_right h] at heq
    linarith
  · rw [max_eq_left h] at heq
    linarith

#print axioms doubled
#print axioms support
#print axioms leftover
#print axioms unflipped
#print axioms secondSide
#print axioms productCost
#print axioms highTail
#print axioms capacity
end BOC.HeightCachalote
