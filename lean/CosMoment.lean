import Mathlib

namespace BOC.CosMoment

theorem extract {ι : Type*} (p c q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, -1 ≤ c i) (hq : ∀ i, 0 ≤ q i)
    (h₁ : HasSum p 1)
    {a b : ℝ} (h₂ : HasSum (fun i => p i * c i) a)
    (h₃ : HasSum (fun i => p i * q i) b)
    (ha : a ≤ -(1/2)) (hb : b ≤ 2) :
    ∃ i, c i < -(1/4) ∧ q i < 8 := by
  by_contra! h
  have e : 0 ≤ 9*a + 9/4*1 + b := by
    have s := ((h₂.mul_left 9).add (h₁.mul_left (9/4))).add h₃
    apply s.nonneg
    intro i
    change 0 ≤ 9*(p i*c i) + 9/4*p i + p i*q i
    have g : 0 ≤ 9*c i + 9/4 + q i := by
      by_cases hi : c i < -(1/4)
      · linarith [hc i, h i hi]
      · linarith [hq i]
    nlinarith [mul_nonneg (hp i) g]
  linarith

end BOC.CosMoment
#print axioms BOC.CosMoment.extract
