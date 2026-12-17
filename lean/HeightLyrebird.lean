import Mathlib

namespace BOC.HeightLyrebird

def hinge (j a : ℤ) := max 0 (j-a)

theorem pair (j k a : ℤ) (ha : 0 ≤ a) :
    hinge j (k-a)+hinge j (k+a) =
      2*hinge j k+max 0 (a-|j-k|) := by
  unfold hinge
  grind

theorem inside (a c h : ℤ) (hc : h ≤ c) :
    max 0 (c-h)-max 0 (a-h) ≤ c-a := by omega

theorem outside (a c h : ℤ) (hc : c ≤ h) :
    max 0 (c-h)-max 0 (a-h) ≤ 0 := by omega

theorem central (a c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    max 0 (c-0)-max 0 (a-0)=c-a := by omega

theorem radius (c u g t : ℤ) (ht : t=0 ∨ t=1) (hg : |g| ≤ c+4*u) :
    |(c+4*u)*(2*t-1)+g| = c+4*u+(2*t-1)*g := by
  rcases ht with rfl | rfl <;> ring_nf <;> grind

theorem signedSum (f r x y : ℝ) :
    (2*f-1)*x+(2*r-1)*y=2*(f*x+r*y)-(x+y) := by ring

theorem normalization (d u L H t : ℝ) (h : 4*d*H^2*u=L*t) :
    H^2*(8*d*u)=2*L*t := by linear_combination 2*h

#print axioms pair
#print axioms inside
#print axioms outside
#print axioms central
#print axioms radius
#print axioms signedSum
#print axioms normalization

end BOC.HeightLyrebird
