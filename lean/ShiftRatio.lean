import Mathlib

namespace BOC.ShiftRatio

theorem divide (m a b c u : ℤ) :
    (m + b) * u = (m + a) * (m + c) ↔
      (m + b) * (u - (m + a + c - b)) = (a - b) * (c - b) := by
  constructor <;> intro h <;> linarith

theorem endpoint {m t b c k : ℤ} (ht : 32 ≤ t) (hm : t^2 ≤ m)
    (hb : -t ≤ b ∧ b ≤ t) (hc : -t ≤ c ∧ c ≤ t)
    (hb' : b = -t ∨ b = t ∨ -t ≤ 2*b ∧ 2*b ≤ t)
    (hc' : c = t ∨ 2*c ≤ t) (he : Even k) (hk : k ≠ 0)
    (eq : (m+b)*k = (0-b)*(c-b)) :
    m = t^2 + t ∧ b = -t ∧ c = t ∧ k = 2 := by
  have hpos : 0 < m+b := by nlinarith [hb.1]
  have hsq : b^2 ≤ t^2 := by nlinarith [hb.1, hb.2]
  have hprod : -t^2 ≤ b*c ∧ b*c ≤ t^2 := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hc.2),
                  mul_nonneg (show 0 ≤ t+b by omega) (show 0 ≤ t+c by omega)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ t+c by omega),
                  mul_nonneg (show 0 ≤ t+b by omega) (sub_nonneg.mpr hc.2)]
  obtain ⟨z, hz⟩ := he
  have htwo : k = 2 := by
    by_contra hn
    rcases (show k ≤ -2 ∨ 4 ≤ k by omega) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hpos.le, hprod.2, hb.1, sq_nonneg b]
    · nlinarith [mul_le_mul_of_nonneg_left h hpos.le, hprod.1, hb.1]
  rw [htwo] at eq ⊢
  rcases hb' with h | h | h
  · subst b
    rcases hc' with h | h
    · subst c
      exact ⟨by nlinarith, rfl, rfl, rfl⟩
    · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ t by omega)]
  · subst b
    nlinarith [hprod.1]
  · have hl : 4*b^2 ≤ t^2 := by nlinarith [h.1, h.2]
    nlinarith [hprod.1, hb.1]

theorem fourth (x y z : ℤ) :
    (x + y) * (z * (x+y-z) - x*y) = (x+y) * (x-z) * (z-y) := by ring

theorem masks (a b x y : ℝ) :
    (a*x - b*y) + (a*x + b*y) = 2*a*x ∧
    (a*x - b*y) - (a*x + b*y) = -2*b*y ∧
    a*((1-x)^2+y^2) = a - 2*a*x + a*(x^2+y^2) := by
  constructor
  · ring
  constructor <;> ring

end BOC.ShiftRatio
#print axioms BOC.ShiftRatio.divide
#print axioms BOC.ShiftRatio.endpoint
#print axioms BOC.ShiftRatio.fourth
#print axioms BOC.ShiftRatio.masks
