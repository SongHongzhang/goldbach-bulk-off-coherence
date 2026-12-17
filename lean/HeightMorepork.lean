import Mathlib

namespace BOC.HeightMorepork

theorem single (z : ℂ) : 1-2*z = -(2*z-1) := by ring

theorem pair (z : ℂ) :
    1-4*z+3*z^2=(1-z)*(1-3*z) ∧ 3*z^2-2*z=z*(3*z-2) := by
  constructor <;> ring

theorem norm (a b z : ℂ) (h : z^2+z+1=0) :
    (a+b*z)*(a+b*z^2)=a^2-a*b+b^2 := by
  linear_combination (a*b+b^2*(z-1))*h

theorem unitNorm :
    (1+2+4 : ℤ)%5 ≠ 0 ∧ (1+1+1 : ℤ)%5 ≠ 0 ∧
    (1+3+9 : ℤ)%5 ≠ 0 ∧ (4+6+9 : ℤ)%5 ≠ 0 := by decide

theorem width (m : ℚ) :
    2*(m*(m+1)*(2*m+1)/6)-(m+1)*(m*(m+1)/2)=m*(m^2-1)/6 := by ring

theorem split (x y : ℤ) :
    x^4-y^4=(x^2-y^2)*(x^2+y^2) := by ring

theorem residue (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) :
    x^2+x*y+y^2 ≥ max x y ^2 := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem strip (d r a b c : ℤ) :
    (b*d+a) + b*r - (b*(d+r)+c) = a-c := by ring

#print axioms single
#print axioms pair
#print axioms norm
#print axioms unitNorm
#print axioms width
#print axioms split
#print axioms residue
#print axioms strip

end BOC.HeightMorepork
