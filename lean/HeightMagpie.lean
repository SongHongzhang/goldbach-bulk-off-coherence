import Mathlib

namespace BOC.HeightMagpie

theorem plusSquare (a b : ℝ) : (a+b)+(a+b)=2*(a+b) := by ring

theorem minusSquare (a b : ℝ) : (a-b)-(b-a)=2*(a-b) := by ring

theorem cross (a b : ℝ) : (a-b)+(b-a)=0 ∧ (a+b)-(a+b)=0 := by
  constructor <;> ring

theorem pairEnergy (a b c d : ℝ) :
    (a+b+(c-d))^2+(a+b-(c-d))^2=2*(a+b)^2+2*(c-d)^2 := by ring

theorem cyclicEnergy (a b : ℝ) :
    2*(a+b)^2+2*(a-b)^2=4*(a^2+b^2) := by ring

theorem binaryPair (a b c d : ZMod 2) :
    (a+b)+(c-d)=(a+b)-(c-d) := by
  have h : (2 : ZMod 2) = 0 := by decide
  linear_combination (c-d)*h

theorem noOther (x : ℕ) (h : x ∣ 4) (hx : 0 < x) :
    x=1 ∨ x=2 ∨ x=4 := by
  obtain ⟨k,hk⟩ := h
  have hh : x ≤ 4 := Nat.le_of_dvd (by decide) ⟨k,hk⟩
  interval_cases x <;> omega

theorem smithCount (d r s t : ℕ) (h : r+s+t=d) (hh : s+2*t=d) :
    t=r ∧ s=d-2*r := by omega

theorem blockSize (d r : ℕ) (h : 2*r<d) (he : Even d) :
    2*(r+1) ≤ d := by
  obtain ⟨i, hi⟩ := he
  omega

theorem inRange (x d r : ℕ) (h : d=32*x) (hx : 0 < x)
    (hr : 4*r ≤ d+10*x) : 2*r<d := by omega

#print axioms plusSquare
#print axioms minusSquare
#print axioms cross
#print axioms pairEnergy
#print axioms cyclicEnergy
#print axioms binaryPair
#print axioms noOther
#print axioms smithCount
#print axioms blockSize
#print axioms inRange

end BOC.HeightMagpie
