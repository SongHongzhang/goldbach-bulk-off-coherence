import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepPhase

theorem strength (F G L d m : ℝ) (h : 0 < L) (hd : L ≤ d)
    (hF : 0 ≤ F) (hG : G ≤ L) (hf : F ≤ L)
    (hm : m^2 ≤ F*G) : m ≤ d := by
  nlinarith [mul_le_mul_of_nonneg_left hG hF, mul_le_mul_of_nonneg_right hf h.le]

theorem localCost (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d)
    (h : a*b ≤ c*d) : a/d ≤ c/b := by
  rw [div_le_div_iff₀ hd hb]
  exact h

theorem cancellation (x y a b : ℝ) :
    (a*x+a*y)*(b*x+b*y)-a*b*(x-y)^2 = 4*a*b*x*y := by ring

theorem bracket (l t r p a b c e d : ℝ)
    (hl : l ≤ t) (hr : t ≤ r) (hp : 0 ≤ p)
    (ha : a ≤ b) (hc : b ≤ c) (h : (c-a)*p ≤ d)
    (h1 : -e ≤ l-a*p) (h2 : r-c*p ≤ e) :
    -(e+d) ≤ t-b*p ∧ t-b*p ≤ e+d := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right ha hp, mul_le_mul_of_nonneg_right hc hp]

theorem center (x y b n k e : ℝ) (hn : 0 < n) (hk : 0 ≤ k)
    (hx : x-y = b/(n*(1+k))+e) (hb : b ≤ n*e) (he : 0 ≤ e) :
    x-y ≤ 2*e := by
  have ht : 0 < n*(1+k) := mul_pos hn (by linarith)
  have h : b/(n*(1+k)) ≤ e := by
    rw [div_le_iff₀ ht]
    nlinarith [mul_nonneg (mul_nonneg hn.le hk) he]
  linarith

theorem apart (a b k j : ℕ) (h : j ∣ a-b)
    (hlt : a-b < j) (hk : k = a-b) : k = 0 := by
  by_contra hn
  have hp : 0 < a-b := Nat.pos_of_ne_zero (hk ▸ hn)
  exact (not_le.mpr hlt) (Nat.le_of_dvd hp h)

#print axioms strength
#print axioms localCost
#print axioms cancellation
#print axioms bracket
#print axioms center
#print axioms apart

end BOC.HeightStepPhase
