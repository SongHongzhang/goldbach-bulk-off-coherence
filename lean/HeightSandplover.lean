import Mathlib

namespace BOC.HeightSandplover

theorem forced (r q s t : ℝ) (h : r-2*s+t ≤ q) (ht : 0 ≤ t) :
    r/2-q/2 ≤ s := by linarith

theorem outside (r q h m u s : ℝ) (hh : 0 < h)
    (hs : r/2-q/2 ≤ s) (hm : s ≤ h*(m-u)) :
    u ≤ m-(r-q)/(2*h) := by
  have : (r-q)/(2*h) ≤ m-u := by
    apply (div_le_iff₀ (by positivity : 0 < 2*h)).mpr
    nlinarith
  linarith

theorem lost (p b h : ℝ) (hp : h/2 ≤ p) (hb : b < h/4) :
    h/4 ≤ p-b := by linarith

theorem charge (h a u v c : ℝ) (hh : 0 < h)
    (ha : a*h/4 ≤ c) (hu : v ≤ 4*u) :
    a+v ≤ 4*c/h+4*u := by
  have : a ≤ 4*c/h := by apply (le_div_iff₀ hh).mpr; linarith
  linarith

theorem cap (h l d e x r : ℝ)
    (h₁ : r/2-x ≤ (h-l)*d+l*e)
    (h₂ : 0 < h-l) :
    (r/2-x-l*e)/(h-l) ≤ d := by
  apply (div_le_iff₀ h₂).mpr
  nlinarith

theorem reciprocal (t : ℝ) (ht : t < 1) :
    1+t ≤ 1/(1-t) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-t)).mpr
  nlinarith [sq_nonneg t]

#print axioms forced
#print axioms outside
#print axioms lost
#print axioms charge
#print axioms cap
#print axioms reciprocal

end BOC.HeightSandplover
