import Mathlib

namespace BOC.HeightWheatear


theorem budget (m t j : ℝ) (ht : 0 ≤ t) (hj : 1 ≤ j)
    (hb : t*j ≤ m/16) : m-t-4*t*j ≥ m/2 := by
  nlinarith

theorem halfLeft (m r s : ℝ) (hm : 0 ≤ m)
    (hr : m/2 ≤ r) (hs : s ≤ m/256) : m/4 ≤ r-s := by linarith

theorem dyadic (t u w : ℝ) (hu : t/2 ≤ u) (hw : w ≤ t/2) :
    w ≤ u := by linarith

theorem failure (x y n b r : ℝ) (hr : 0 ≤ r) (hn : 0 ≤ n) (hx : x ≤ 1-y)
    (hy : 2*r ≤ n*y) (hb : b ≤ r/2) : b+n*(x-1) ≤ -r := by
  nlinarith

theorem layerLoss (p q e e' z : ℝ)
    (h : e ≤ p*z) (hh : e' ≤ 2*e+2*q) :
    e' ≤ 2*p*z+2*q := by linarith

theorem frontier (t j m z : ℝ) (h : m/32 < t*j)
    (hl : 31*t*j/32 ≤ z) (hm : 0 ≤ m) : m/64 ≤ z - (t/4)*j := by
  nlinarith

theorem bridge (m x y : ℝ) (hm : 0 ≤ m)
    (hx : m/64 ≤ x) (hy : m/64 ≤ y) :
    m^2/8192 ≤ x*(y-m/256) := by
  nlinarith [mul_le_mul_of_nonneg_left
    (show m/128 ≤ y-m/256 by linarith) (show 0 ≤ x by linarith)]

theorem usable (m t j g : ℝ) (hm : 0 < m) (hj : 0 < j)
    (h : t*j ≤ m) (hg : m^2/8192 ≤ 2*j*g) :
    t*m/16384 ≤ g := by
  apply le_of_mul_le_mul_left _ hj
  nlinarith [mul_le_mul_of_nonneg_right h hm.le]

theorem reduction (t u v : ℝ) (hu : t/4 ≤ u) (hv : v ≤ t-u) :
    v ≤ 3*t/4 := by linarith

theorem averaged (t u p : ℝ) (ht : 0 ≤ t) (hp : 1/2 ≤ p)
    (h : u ≤ p*(3*t/4)+(1-p)*t) : u ≤ 7*t/8 := by nlinarith

#print axioms budget
#print axioms halfLeft
#print axioms dyadic
#print axioms failure
#print axioms layerLoss
#print axioms frontier
#print axioms bridge
#print axioms usable
#print axioms reduction
#print axioms averaged
end BOC.HeightWheatear
