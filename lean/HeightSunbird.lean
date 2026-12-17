import Mathlib

namespace BOC.HeightSunbird

theorem determinantPair (a b c : ℤ) (hb : Odd b) :
    (2*a)*(2*c)-b^2 ≡ -1 [ZMOD 4] := by
  obtain ⟨k,hk⟩ := hb
  rw [Int.modEq_iff_dvd, hk]
  exact ⟨k^2+k-a*c, by ring⟩

theorem oddSize (m : ℕ) (h : Odd m) : (-1 : ℤ)^m = -1 := by
  exact h.neg_one_pow

theorem impossible : ¬ ((1 : ℤ) ≡ -1 [ZMOD 4]) := by decide

theorem congruence (a b c x y : ℤ) :
    2*a*x^2+2*b*x*y+2*c*y^2=2*(a*x^2+b*x*y+c*y^2) := by ring

theorem row (x t : ℤ) (h : x=2*t) : 2 ∣ x := ⟨t,h⟩

theorem diag (x t : ℤ) (h : 2*x=2*t*2) : 2 ∣ x := by
  exact ⟨t, by linarith⟩

theorem relative (n m x i : ℤ) :
    2*(m+x)-(2*(n+x)-i)=i+2*(m-n) := by ring

theorem charge (x y d : ℤ) (hx : 4*d ≤ x) (hy : 4*d ≤ y)
    (h : ¬(x=4*d ∧ y=4*d)) : 8*d+1 ≤ x+y := by omega

theorem interior (d x r : ℕ) (h : 32*x ≤ d) (hx : 0 < x)
    (hr : 4*r ≤ d+10*x) : 2*r < d := by omega

#print axioms determinantPair
#print axioms oddSize
#print axioms impossible
#print axioms congruence
#print axioms row
#print axioms diag
#print axioms relative
#print axioms charge
#print axioms interior

end BOC.HeightSunbird
