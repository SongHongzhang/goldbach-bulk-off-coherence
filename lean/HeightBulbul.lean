import Mathlib

namespace BOC.HeightBulbul

theorem deletedDegree (x loss b : ℝ) (hl : loss ≤ b/32) (hx : 29*b/32 ≤ x) :
    7*b/8 ≤ x-loss := by linarith

theorem inducedNorm (e m k : ℝ) (he : e ≤ m/32) (hk : m ≤ 2*k) :
    e ≤ k/16 := by linarith

theorem pivotGap (s n v d : ℕ) (hn : n ≤ v) (h : (s : ℤ) - n < d) :
    (s : ℤ) - v < d := by omega

theorem copies (a b s t : ℕ) (h : b*s ≤ a*t) (u : ℕ) (hu : u ≤ b*s) :
    u ≤ a*t := hu.trans h

theorem layerMass (u w a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (u*a)*(w*b)*(1/a) = u*(w*b) ∧ (u*a)*(w*b)*(1/b) = w*(u*a) := by
  constructor <;> field_simp

theorem marginal (a b x y : ℝ) :
    a*x+b*y-(a+b)*y=a*(x-y) := by ring

theorem recover (x y : ℝ) :
    2*((2/3)*x+(1/3)*y)-((1/3)*x+(2/3)*y) = x ∧
    2*((1/3)*x+(2/3)*y)-((2/3)*x+(1/3)*y) = y := by
  constructor <;> ring

theorem largePrime (a b u v p : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u ≤ a/p) (ht : v ≤ b/p) :
    |((a-u)-(b-v))-(a-b)| ≤ (a+b)/p := by
  rw [abs_le, add_div]
  constructor <;> linarith

theorem loss (n m e : ℝ) (hn : n ≠ 0) :
    n*(1-(n-m+e)/n) = m-e := by field_simp; ring

theorem commonFactor (a b l : ℝ) :
    a*(1-l)-b*(1-l)=(a-b)*(1-l) := by ring

#print axioms deletedDegree
#print axioms inducedNorm
#print axioms pivotGap
#print axioms copies
#print axioms layerMass
#print axioms marginal
#print axioms recover
#print axioms largePrime
#print axioms loss
#print axioms commonFactor
end BOC.HeightBulbul
