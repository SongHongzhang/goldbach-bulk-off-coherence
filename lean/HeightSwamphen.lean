import Mathlib

namespace BOC.HeightSwamphen

theorem midpointCost (x y d m u : ℝ) (hx : x ≤ u) (hy : y ≤ u)
    (hm : 0 ≤ m) (h : m ≤ (x+y)/2-d/4) : d ≤ 4*u := by linarith

theorem decouple (x y : ℝ) :
    ((x+y)^2+(x-y)^2)/2=x^2+y^2 := by ring

theorem survive (x y : ℤ) (hx : x ≠ 0) : x+y ≠ 0 ∨ -x+y ≠ 0 := by omega

theorem unionBound (u k m s q a : ℝ) (ha : 0 < a)
    (hs : m/2 ≤ s) (hc : s ≤ 25*u+25*q/a^2) (hq : q ≤ 4*k*u) :
    m ≤ 50*u+200*k*u/a^2 := by
  have h := div_le_div_of_nonneg_right (show 25*q ≤ 25*(4*k*u) by linarith) (sq_pos_of_pos ha).le
  rw [show 25*(4*k*u)=100*k*u by ring] at h
  rw [show 200*k*u/a^2 = 2*(100*k*u/a^2) by ring]
  linarith

theorem greedy (u k n p a : ℝ) (hp : 0 < p) (hk : 1 ≤ k*p) (hk' : k*p ≤ 2)
    (hu : 0 ≤ u) (hn : u ≤ n/30000) (ha : u/a^2 ≤ p*n/30000) :
    50*u+200*k*(u/a^2) ≤ n*(450/30000) := by
  have h : 0 ≤ k := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha h,
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ n by linarith)]

theorem diameter (k p n m x : ℝ) (hp : 0 < p) (hn : 0 ≤ n)
    (hk : 1 ≤ k*p) (hx : k*x ≤ n*(450/30000)) (hm : p*n/12 ≤ m) : x ≤ m/4 := by
  have h : 0 < k := by nlinarith
  apply le_of_mul_le_mul_left _ h
  nlinarith [mul_le_mul_of_nonneg_left hm h.le, mul_le_mul_of_nonneg_right hk hn]

theorem mixed (x y d : ℝ) (hx : 7*d/4 ≤ x) (hy : y ≤ 3*d/4) :
    d/4 ≤ x-2*y := by linarith

theorem rates (r s : ℝ) (hr : 15/128 ≤ 1-r) (hs : s ≤ 8/7) :
    7/32-2*(1-r) ≤ -1/64 ∧ (s-1)/2-3/32 ≤ -1/64 := by
  constructor <;> linarith

#print axioms midpointCost
#print axioms decouple
#print axioms survive
#print axioms unionBound
#print axioms greedy
#print axioms diameter
#print axioms mixed
#print axioms rates

end BOC.HeightSwamphen
