import Mathlib

namespace BOC.WalkCap

noncomputable def p (x : ℝ) : ℝ := 1 + 457/1000*x + 4/100*x^2 + 14/10000*x^3

theorem positive {x : ℝ} (hx : |x| ≤ 1) : 1/2 ≤ p x ∧ p x ≤ 3/2 := by
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp (show |x^2| ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2)
  have h3 := abs_le.mp (show |x^3| ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 3)
  unfold p
  constructor <;> linarith

theorem majorant {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1) :
    2 + 26168/10000*z + 496992/1000000*z^2 + 363736/10000000*z^3
      < 3439/1000 * p (2*z-1) := by
  unfold p
  nlinarith [mul_nonneg hz (sub_nonneg.mpr h), pow_nonneg hz 3]

theorem threshold :
    (3439/1000 : ℝ)^4/2 < 69936/1000 ∧
    4*(6/5 : ℝ)*(177/200) = 4248/1000 := by norm_num

theorem cost {B E : ℝ} (hb : B ≤ 4658/100) (he : E ≤ 10245/100000000) :
    B*(1/1152+1/100000000)+41*E < 447/10000 := by
  linarith

theorem trim {a b c : ℝ} (f : ℝ → ℝ) (x : ℝ)
    (h : x ≤ b) (ha : a ≤ b) (hc : b ≤ c) :
    f (max (min x c) a) = f (min (max x a) b) := by
  rw [min_eq_left (h.trans hc), min_eq_left (max_le h ha)]

end BOC.WalkCap

#print axioms BOC.WalkCap.positive
#print axioms BOC.WalkCap.majorant
#print axioms BOC.WalkCap.threshold
#print axioms BOC.WalkCap.cost
#print axioms BOC.WalkCap.trim
