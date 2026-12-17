import Mathlib

namespace BOC.HeightSparrowhawk

theorem crtNum (b d p q v a c : ℤ) (ha : (d*p)*a ≡ 1 [ZMOD q])
    (hc : (p*q)*c ≡ 1 [ZMOD d]) :
    let r := v*(d*p)*a+b*(p*q)*c
    r ≡ 0 [ZMOD p] ∧ r ≡ v [ZMOD q] ∧ r ≡ b [ZMOD d] := by
  dsimp
  rw [Int.modEq_iff_dvd] at ha hc
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hc
  simp only [Int.modEq_iff_dvd]
  refine ⟨⟨-v*d*a-b*q*c, by ring⟩, ⟨v*i-b*p*c, ?_⟩, ⟨b*j-v*p*a, ?_⟩⟩
  · linear_combination v*hi
  · linear_combination b*hj

theorem phase (b d p q v a c : ℝ) (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) :
    (v*(d*p)*a+b*(p*q)*c)/(d*p*q)=v*a/q+b*c/d := by
  field_simp

theorem firstExponent (s y : ℝ) :
    1-s+(s+(s-1))/2+(2*s-1)*(7/20)+y/4 =
    1+(7*s/10+y/4-17/20) := by ring

theorem secondExponent (s y : ℝ) :
    1-s+(s+(s-1))/2+(2*s-1)*(3/8)+(s-1+y)/8 =
    1+(7*s/8+y/8-1) := by ring

theorem saving (s y : ℝ) (hs : s ≤ 1026/1000) (hy : y ≤ s-1/2) :
    7*s/10+y/4-17/20 ≤ -3/10000 ∧ 7*s/8+y/8-1 ≤ -365/10000 := by
  constructor <;> linarith

theorem mass (l h : ℝ) :
    (l+26/1000*h)^2/2-(l+5/1000*h)^2/2=
      (21/1000*h)*(l+31/2000*h) := by ring

theorem residual (x y p q t u m : ℝ) (hx : p*t=x) (hy : q*u=y)
    (hm : m ≤ p*q) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    4*m*t*u ≤ (x+y)^2 := by
  rw [← hx, ← hy]
  linarith [mul_le_mul_of_nonneg_right hm (mul_nonneg ht hu), sq_nonneg (p*t-q*u)]

theorem newCut : (2:ℚ)-1026/1000=974/1000 := by norm_num

#print axioms crtNum
#print axioms phase
#print axioms firstExponent
#print axioms secondExponent
#print axioms saving
#print axioms mass
#print axioms residual
#print axioms newCut

end BOC.HeightSparrowhawk
