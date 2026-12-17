import Mathlib

namespace BOC.HeightStonechat

theorem twoLoss (k b z r : ℕ) (hub : z ≤ 2*b) (h : k ≤ r+z) :
    k ≤ r+2*b := by omega

theorem edgeChange (k b a : ℕ) (h : k ≤ b+a) (ha : a ≤ 1) :
    k ≤ b+1 := by omega

theorem weightedSum (k m e : ℝ) (hm : k ≤ m) (he : 0 ≤ e) (hk : 0 ≤ k) :
    k+(m-k)*e ≤ k+m*e ∧ k ≤ k+(m-k)*e := by
  constructor <;> nlinarith

theorem twoPoint (p d : ℝ) :
    p*((1-p)*d)^2+(1-p)*(-p*d)^2=p*(1-p)*d^2 := by ring

theorem twoPointBound (p d : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (hd : d^2 ≤ 1) :
    p*((1-p)*d)^2+(1-p)*(-p*d)^2 ≤ p := by
  rw [twoPoint]
  have := mul_le_mul_of_nonneg_left hd (mul_nonneg hp (sub_nonneg.mpr hq))
  nlinarith

theorem risk (s t v : ℝ) (hs : 4*s*v ≤ t) (h : 0 ≤ s) :
    -s*t+2*s^2*v ≤ -(s*t)/2 := by
  linarith [mul_le_mul_of_nonneg_left hs h]

theorem sandwich (k r p m d b e : ℝ) (hk : k ≤ m+d)
    (hr : m ≤ r+d+b) (hl : r ≤ p) (hu : p ≤ k+e) :
    m-p ≤ d+b ∧ p-m ≤ d+e := by constructor <;> linarith

theorem expectedLoss (m d t : ℝ) :
    2*(m*d*t^2)/t=2*m*d*t := by
  by_cases ht : t=0
  · simp [ht]
  field_simp

theorem powers :
    (1:ℚ)+501/1000-2*(2/3) < 17/100 ∧
    2*(17/100:ℚ)-(1-2/3) > 1/200 ∧
    (17/100:ℚ)+2/3 < 84/100 := by norm_num

#print axioms twoLoss
#print axioms edgeChange
#print axioms weightedSum
#print axioms twoPoint
#print axioms twoPointBound
#print axioms risk
#print axioms sandwich
#print axioms expectedLoss
#print axioms powers

end BOC.HeightStonechat
