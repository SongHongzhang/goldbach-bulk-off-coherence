import Mathlib

namespace BOC.HeightMurrelet

theorem signed (p q t u : ℝ) (h : p+q=t) :
    (p+u)+(q+u)=t+2*u := by linarith

theorem gain (a b c l u : ℝ) (h : a ≤ c+l) (g : c-u ≤ b) :
    (c-b)-(c-a) ≤ l+u := by linarith

theorem minor (k c w b z l r e : ℝ)
    (h : k-c ≥ w+z-e) (h₁ : k-c+b-l*r ≤ w) (h₂ : 0 ≤ z) :
    b ≤ e+l*r := by linarith

theorem counts (r s d j : ℕ) (a : j ≤ r) (b : j ≤ s) (g : j ≤ d) :
    j ≤ min r s ∧ d-j+j=d := by omega

theorem forced (b e l r m : ℝ) (hl : 0 < l)
    (h : b ≤ e+l*r) (k : e ≤ b-l*m) : m ≤ r := by
  apply le_of_mul_le_mul_left _ hl
  linarith

#print axioms signed
#print axioms gain
#print axioms minor
#print axioms counts
#print axioms forced

end BOC.HeightMurrelet
