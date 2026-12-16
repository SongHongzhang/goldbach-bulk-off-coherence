import Mathlib

namespace BOC.HeightGannet

open Finset

theorem centeredWeight (t : ℝ) : 1+t^2-2*t = (1-t)^2 := by ring

theorem shiftedWeight (R : ℝ) :
    5/R*(16/25) = (16/5)/R := by ring

theorem floorControl (N a R g u : ℝ) (hn : 0 < N) (hg : 0 < g)
    (hu : 0 < u) (hr : 0 < R) (ha : a ≤ R*g/(N*u))
    (hb : R*g/(N*u) < a+1) :
    0 ≤ 1-N*a*u/(R*g) ∧ 1-N*a*u/(R*g) ≤ N*u/(R*g) := by
  have hrg := mul_pos hr hg
  rw [le_div_iff₀ (mul_pos hn hu)] at ha
  rw [div_lt_iff₀ (mul_pos hn hu)] at hb
  constructor
  · rw [sub_nonneg, div_le_iff₀ hrg]
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hrg]
    linarith

theorem boundWeight (t : ℝ) (ht : 0 ≤ t) (hs : t ≤ 1/5) :
    16/25 ≤ (1-t)^2 ∧ (1-t)^2 ≤ 1 := by
  constructor <;> nlinarith

theorem relativeRounding (N R D g : ℝ) (hn : 0 < N) (hd : 0 < D)
    (hr : D*N ≤ R) (hg : 16/25 ≤ g) :
    N*(16/5)/(R*g) ≤ 5/D := by
  have hp : 0 < R := lt_of_lt_of_le (mul_pos hd hn) hr
  rw [div_le_div_iff₀ (mul_pos hp (by linarith : 0 < g)) hd]
  nlinarith [mul_le_mul_of_nonneg_left hg hp.le]

theorem aggregate (t m a b d g c u r : ℝ) :
    m*t + g*c + a*(2*b*d*t + u*t*(b*d-r)) -
    ((m+2*a*b*d)*t+a*b*d*u*t) = g*c-a*u*t*r := by ring

theorem beyondDet (a b d u t g z : ℝ) (h : 0 ≤ a*b*d*u*t)
    (hg : 0 < g) (hz : 0 < z) : 0 < a*b*d*u*t + g*z :=
  add_pos_of_nonneg_of_pos h (mul_pos hg hz)

theorem calibration (x b u t : ℝ) (h : b ≤ x) (hu : 0 < u) :
    (b-t)/u ≤ (x-t)/u := by gcongr

#print axioms centeredWeight
#print axioms shiftedWeight
#print axioms floorControl
#print axioms boundWeight
#print axioms relativeRounding
#print axioms aggregate
#print axioms beyondDet
#print axioms calibration

end BOC.HeightGannet
