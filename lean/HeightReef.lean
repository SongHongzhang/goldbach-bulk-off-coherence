import Mathlib

namespace BOC.HeightReef

open Finset

theorem normProduct (a b c d w x y z : ℤ) :
    (a*w-b*x-c*y-d*z)^2 + (a*x+b*w+c*z-d*y)^2 +
    (a*y-b*z+c*w+d*x)^2 + (a*z+b*y-c*x+d*w)^2 =
    (a^2+b^2+c^2+d^2)*(w^2+x^2+y^2+z^2) := by ring

theorem primitiveOdd (a b c d : ℤ) :
    (a^2+b^2+c^2+d^2)+(a^2+b^2-c^2-d^2)+(a^2-b^2+c^2-d^2)+
      (a^2-b^2-c^2+d^2) = 4*a^2 := by ring

theorem pairingThree (a b c k : ℕ) (h : a = 0) (h₁ : a+c = 2*k)
    (h₂ : b+b = 2*k) : b = k ∧ c = 2*k := by omega

theorem splitBasis {F : Type*} [Field F] (u v x y : F) (h : u^2+v^2 = -1)
    (h₁ : u*x+v*y = 0) (h₂ : v*x-u*y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · linear_combination x*h - u*h₁ - v*h₂
  · linear_combination y*h - v*h₁ + u*h₂

theorem innerExponents (n t : ℤ) (h : -n ≤ t) (h' : t ≤ n) :
    0 < n+1-t ∧ n+1-t < 3*(n+1)+t ∧ (n+1-t)+(3*(n+1)+t) = 4*(n+1) := by
  omega

theorem factor (x y : ℝ) : (1+x+y+x*y)/4 = ((1+x)/2)*((1+y)/2) := by ring

theorem centeredLog (x : ℝ) :
    Real.log ((1+Real.exp (-x))/2) = -x/2 + Real.log (Real.cosh (x/2)) := by
  have e : (1+Real.exp (-x))/2 = Real.exp (-x/2) * Real.cosh (x/2) := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add,
      show -x/2+x/2=0 by ring, show -x/2 + -(x/2) = -x by ring, Real.exp_zero]
  rw [e, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]

theorem quadratic (b t x : ℝ) :
    (((b-t)*x)^2+((3*b+t)*x)^2-((b+t)*x)^2-((3*b-t)*x)^2)/8 =
      b*t*x^2 := by ring

theorem weight (n t : ℝ) (hn : 0 < n) (h : -n ≤ t) (h' : t ≤ n) :
    |t/n| ≤ 1 := by
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul]
  exact abs_le.mpr ⟨h,h'⟩

theorem combine (f j v m ε δ : ℝ) (hv : |v - (f+m)| ≤ ε)
    (hj : |j - f| ≤ δ) (hl : m - 1/2304 ≤ v) :
    -1/2304 - ε - δ ≤ j := by
  linarith [(abs_le.mp hv).2, (abs_le.mp hj).1]

#print axioms normProduct
#print axioms primitiveOdd
#print axioms pairingThree
#print axioms splitBasis
#print axioms innerExponents
#print axioms factor
#print axioms centeredLog
#print axioms quadratic
#print axioms weight
#print axioms combine

end BOC.HeightReef
