import Mathlib

namespace BOC.HeightSpin

open Finset

theorem signs (b x y a c : ℤ) :
    (b+x*a)*(b+y*c) + (b-x*a)*(b-y*c) = 2*(b^2+x*y*a*c) := by ring

theorem close (b d x a : ℤ) (ha : a^2=1) :
    (b+x*a)*(b+d*a)+(b-x*a)*(b-d*a) = 2*(b^2+x*d) := by
  linear_combination 2*x*d*ha

theorem spinDiff (b d L u : ℤ) :
    ((2*b*L)^4+16*(d^3)*L^2*u) -
    ((2*b*L)^4-16*(d^3)*L^2*u) = 32*d^3*L^2*u := by ring

theorem opposite (u v r s : ℝ) :
    (u*r+v*s)-(v*r+u*s)=(u-v)*(r-s) := by ring

theorem rootUp (x n : ℝ) (hn : 0 < n) (h : 10000*x < n^2) :
    100 * Real.sqrt x < n := by
  rw [mul_comm, ← lt_div_iff₀ (by norm_num : (0:ℝ)<100)]
  rw [Real.sqrt_lt' (by positivity)]
  linarith

theorem rootDown (x n : ℝ) (hn : 0 ≤ n) (h : n^2 < 10000*x) :
    n < 100 * Real.sqrt x := by
  rw [mul_comm, ← div_lt_iff₀ (by norm_num : (0:ℝ)<100)]
  rw [Real.lt_sqrt (by positivity)]
  linarith

theorem reversed :
    Real.sqrt 933 - Real.sqrt 667 + 2*(Real.sqrt 932 - Real.sqrt 668) <
    Real.sqrt 1196 - Real.sqrt 404 := by
  linarith [rootUp 933 3055 (by norm_num) (by norm_num),
    rootDown 667 2582 (by norm_num) (by norm_num),
    rootUp 932 3053 (by norm_num) (by norm_num),
    rootDown 668 2584 (by norm_num) (by norm_num),
    rootDown 1196 3458 (by norm_num) (by norm_num),
    rootUp 404 2010 (by norm_num) (by norm_num)]

theorem exampleSum :
    (-99:ℤ)*4+(-99+78+77+77)+2*(-99+77+77+77) = 1 := by norm_num

theorem signTest (x m : ℝ) (hm : 0 < m) : 0 ≤ m*x ↔ 0 ≤ x := by
  exact mul_nonneg_iff_of_pos_left hm

#print axioms signs
#print axioms close
#print axioms spinDiff
#print axioms opposite
#print axioms rootUp
#print axioms rootDown
#print axioms reversed
#print axioms exampleSum
#print axioms signTest

end BOC.HeightSpin
