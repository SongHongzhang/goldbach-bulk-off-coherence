import Mathlib

namespace BOC.HeightPiapiac

theorem common (x y z : ℂ) (hx : x * star x = 1) :
    x*y * star (x*z) = y * star z := by
  rw [star_mul]
  calc
    _ = x * star x * (y * star z) := by ring
    _ = _ := by rw [hx, one_mul]

theorem realRow (x y z w : ℝ) :
    2*(8-2*x-2*z) + 4*(2+2*x)*(2+2*y) + 8*(3-2*w)
    + 6*(3-2*x) + 8*(3-2*y) + 2*(3+2*z) = 104+16*(x*y-w) := by ring

theorem localRow (x y z t : ℝ) :
    2*(1-(1-t)*x*z) + 4*(1-(1-t)*x)*(1-(1-t)*y) + 24 =
    30-4*(1-t)*(x+y) + 4*(1-t)^2*x*y - 2*(1-t)*x*z := by ring

theorem half (x y z : ℝ) :
    2*(1-x*z/2) + 4*(1-x/2)*(1-y/2) + 24 =
    30-2*(x+y)+x*(y-z) := by ring

theorem average (x : ℂ) (h : star x * x = 1) :
    star (1-x) * (1-x) = 2 - x - star x := by
  rw [star_sub, star_one]
  linear_combination h

theorem jointly (a b c d : ℕ) (ha : d ∣ a) (hc : d ∣ c)
    (he : a+c = b) : d ∣ b := he ▸ dvd_add ha hc

theorem sign (M D n : ℝ) (hn : 0 < n)
    (h : D ≥ M-n/2304) : (M-D)/n ≤ 1/2304 := by
  rw [div_le_iff₀ hn]
  linarith

#print axioms common
#print axioms realRow
#print axioms localRow
#print axioms half
#print axioms average
#print axioms jointly
#print axioms sign

end BOC.HeightPiapiac
