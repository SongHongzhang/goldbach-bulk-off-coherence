import Mathlib

namespace BOC.HeightSungrebe

theorem gramEntry (x y u v d : ℝ) (hu : y = d*u) (hv : v = d*x) :
    x*u - v*y = x*u - d^2*x*u := by rw [hu, hv]; ring

theorem lostRank (m r e : ℝ) (hm : 0 < m) (he : 25*e ≤ 2*m)
    (hr : m-r ≤ 25*e/4) :
    0 < r ∧ m ≤ 2*r ∧ 25*e ≤ 4*r := by
  constructor
  · linarith
  · constructor <;> linarith

theorem rootMean (x r e : ℝ) (hr : 0 < r) (h : r*x^2 ≤ e)
    (he : 25*e ≤ 4*r) : x ≤ 2/5 := by
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_left (show (2/5:ℝ)^2 < x^2 by nlinarith) hr]

theorem largeSide (a t s d : ℝ) (ha : 0 < a)
    (ht : t^2 = a*(a+1)) (hb : t ≤ a+1) (hd : d ≤ a+1)
    (hs : t ≤ s) (hp : a ≤ t) :
    a*(s+d) ≤ 2*s^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2*s+2*t-a by linarith)]

theorem smallSide (a t s d : ℝ) (ha : 0 < a)
    (ht : t^2 = a*(a+1)) (hb : t ≤ a+1) (hd : d ≤ a+1)
    (hs : s ≤ t) : a*(s+d) ≤ 2*t^2 := by nlinarith

theorem logTail (s t e l z : ℝ)
    (h : e = s^2-t^2+t^2*l) (hz : t-s ≤ z) (ht : 0 < t) :
    t^2*l ≤ e+2*t*z := by nlinarith [sq_nonneg (s-t)]

theorem expCost (x : ℝ) (hx : x ≤ 4/625+4/25) : Real.exp x < 5/4 := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  nlinarith [Real.exp_pos x]

theorem shortContradiction (v c a : ℝ) (hc : 0 ≤ c)
    (hv : v ≤ 2*a/5) (hb : a*c < 5/2) : v*c < 1 := by
  nlinarith [mul_le_mul_of_nonneg_right hv hc]

theorem retained (n e k r : ℝ) (he : e ≤ n/100)
    (hk : k ≤ n/4) (hr : n-k-50*e ≤ r) : n/4 ≤ r := by linarith

theorem energy (n a r q : ℝ) (hr : n/4 ≤ r) (hq : r*(a/5)^2 ≤ q) :
    a^2*n/100 ≤ q := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg a)]

#print axioms gramEntry
#print axioms lostRank
#print axioms rootMean
#print axioms largeSide
#print axioms smallSide
#print axioms logTail
#print axioms expCost
#print axioms shortContradiction
#print axioms retained
#print axioms energy

end BOC.HeightSungrebe
