import Mathlib

namespace BOC.HeightCayley
open Complex

theorem rotate (y : ℝ) :
    ((1-I*y)/(1+I*y))*(1+I*y) = 1-I*y := by
  have h : 1+I*(y:ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
  exact div_mul_cancel₀ _ h

theorem reflect (y m : ℂ) : 2*(1-I*m)-(1-I*y) = (1+I*y)-2*I*m := by
  ring

theorem spectrum (l a b m : ℂ) (hl : l ≠ 1)
    (h : (l-1)*(a+I*b) = -2*I*m*a) :
    (1+2*I*m/(l-1))*a = -I*b := by
  have hn : l-1 ≠ 0 := sub_ne_zero.mpr hl
  field_simp
  linear_combination h

theorem reciprocal (x y : ℝ) (h : x^2+y^2=1) :
    (x-1)^2+y^2 = 2*(1-x) := by linarith

theorem center (x y m : ℝ) (h : x ≠ 1) (e : x^2+y^2=1) :
    2*m*y/((x-1)^2+y^2) = m*(y/(1-x)) := by
  rw [reciprocal x y e]
  have hn : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp

theorem phase (m t : ℝ) (h : |1+m*t| ≤ 1/2) :
    -3/2 ≤ m*t ∧ m*t ≤ -1/2 := by
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem away (m t : ℝ) (h : |m*t| ≤ 3/2) :
    2 * |t| * |m| ≤ 3 := by
  rw [abs_mul] at h
  nlinarith

theorem mass (g b : ℝ) (h : b ≤ 1/100) (he : g+b=1)
    : 3/4 ≤ 9/10*g-b := by
  linarith

theorem step (a b δ : ℝ) (h : a ≤ 1)
    (he : 0 ≤ δ) : b+a*δ ≤ b+δ := by
  nlinarith

theorem gap (x y : ℝ) (hx : 3/4 ≤ x) (he : |x-y| ≤ 1/8) :
    1/2 < y := by linarith [(abs_le.mp he).2]

#print axioms rotate
#print axioms reflect
#print axioms spectrum
#print axioms reciprocal
#print axioms center
#print axioms phase
#print axioms away
#print axioms mass
#print axioms step
#print axioms gap

end BOC.HeightCayley
