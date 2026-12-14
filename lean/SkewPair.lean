import Mathlib

namespace BOC.SkewPair

open Complex
open scoped ComplexConjugate

noncomputable def q (p : ℝ → ℝ) (b x : ℝ) : ℝ := p (x/b) - b * p (b*x)

theorem flat {p : ℝ → ℝ} {b x : ℝ}
    (lo : ∀ t ≤ 15/32, p t = 1) (hi : ∀ t ≥ 17/32, p t = 0)
    (hb : 9/4 ≤ b) (hx : 15/32 ≤ x) (hx' : x ≤ 1) : q p b x = 1 := by
  have he : x/b ≤ 15/32 := (div_le_iff₀ (by linarith : 0 < b)).mpr (by linarith)
  have hf : 17/32 ≤ b*x := by nlinarith
  rw [q, lo _ he, hi _ hf, mul_zero, sub_zero]

theorem vanish {p : ℝ → ℝ} {b x : ℝ}
    (hi : ∀ t ≥ 17/32, p t = 0)
    (hb : 9/4 ≤ b) (hb' : b ≤ 5/2) (hx : 85/64 ≤ x) : q p b x = 0 := by
  have he : 17/32 ≤ x/b := (le_div_iff₀ (by linarith : 0 < b)).mpr (by linarith)
  have hf : 17/32 ≤ b*x := by nlinarith
  rw [q, hi _ he, hi _ hf, mul_zero, sub_zero]

theorem single {p q : ℝ → ℝ} {x y : ℝ}
    (hi : ∀ t ≥ 17/32, p t = 0)
    (hq : ∀ t, 15/32 ≤ t → t ≤ 1 → q t = 1)
    (hx : 0 ≤ x) (h : x+y = 1) : p x * q y = p x := by
  by_cases e : 17/32 ≤ x
  · rw [hi _ e, zero_mul]
  rw [hq _ (by linarith) (by linarith), mul_one]

theorem layer {p q : ℝ → ℝ} {x y : ℝ}
    (hi : ∀ t ≥ 17/32, p t = 0)
    (hq : ∀ t, 15/32 ≤ t → t ≤ 1 → q t = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y = 1) (hs : p x + p y = 1) :
    p x * q y + p y * q x = 1 := by
  rw [single hi hq hx h, single hi hq hy (by linarith : y+x = 1), hs]

theorem empty {p q : ℝ → ℝ} {x y : ℝ}
    (hi : ∀ t ≥ 17/32, p t = 0) (hq : ∀ t ≥ 85/64, q t = 0)
    (h : 2 ≤ x+y) : p x * q y = 0 := by
  by_cases e : 17/32 ≤ x
  · rw [hi _ e, zero_mul]
  rw [hq _ (by linarith : 85/64 ≤ y), mul_zero]

theorem pole (t : ℝ) :
    (6-8*t)*(9/4-1)/2 + (1-(6-8*t))*(5/2-1)/2 = t := by ring

theorem signed (A B : ℂ) :
    (normSq (A+B) - normSq (A-B))/2 = 2*(A*conj B).re := by
  simp only [normSq_apply, add_re, sub_re, add_im, sub_im, mul_re, conj_re, conj_im]
  ring

theorem diagonal (a : ℝ) (z : ℂ) :
    z * conj (I*a*z) + (I*a*z) * conj z = 0 := by
  rw [map_mul, map_mul, conj_I, conj_ofReal]
  ring

theorem rankOne {c : ℝ} (hc : c ≠ 0) {z : ℂ} (h : c*normSq z = 0) : z = 0 :=
  normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)

end BOC.SkewPair
#print axioms BOC.SkewPair.flat
#print axioms BOC.SkewPair.vanish
#print axioms BOC.SkewPair.single
#print axioms BOC.SkewPair.layer
#print axioms BOC.SkewPair.empty
#print axioms BOC.SkewPair.pole
#print axioms BOC.SkewPair.signed
#print axioms BOC.SkewPair.diagonal
#print axioms BOC.SkewPair.rankOne
