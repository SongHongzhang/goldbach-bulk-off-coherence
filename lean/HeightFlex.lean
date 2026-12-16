import Mathlib

namespace BOC.HeightFlex
open Finset

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι]

theorem leftFactor (r v : ι → R) (b : R) (h : ∑ i, r i = 2*b) :
    ∑ i, r i * ((∑ j, r j*v j)-b*v i) = b * ∑ j, r j*v j := by
  simp_rw [mul_sub, sum_sub_distrib]
  rw [← sum_mul, h]
  simp_rw [show ∀ i, r i * (b*v i) = b*(r i*v i) from fun i => by ring]
  rw [← mul_sum]
  ring

theorem firstTerms (b a c d : R) :
    a*(a^3-2*b*a*c+b^2*d)-(a^2-b*c)^2 = b^2*(a*d-c^2) := by ring

theorem hankel (x y f g : R) :
    x*f*(1-y*g)-y*g*(1-x*f) = x*f-y*g := by ring

theorem branch (z f t : R) (h : t = f + z*f*t) :
    (1-z*f)*t = f := by linear_combination h

theorem minors (b a c d e : R) (i j k l : ℕ) :
    (b^i*a*b^j)*(b^k*e*b^l)-(b^i*c*b^l)*(b^k*d*b^j) =
      b^(i+j+k+l)*(a*e-c*d) := by
  simp only [pow_add]
  ring

theorem modStep (x a b t : R) : a*(x+b*t) = a*x + b*(a*t) := by ring

theorem solve {K : Type*} [Field K] (x y b : K) (hb : b ≠ 0) (k : ℕ) :
    x + (-b)^k*((y-x)/(-b)^k) = y := by
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (neg_ne_zero.mpr hb))]
  ring

theorem pairSolve {K : Type*} [Field K] (u v a b : K) (h : a ≠ b) :
    let z := (u-v)/(a-b)
    let w := u-a*z
    w+a*z = u ∧ w+b*z = v := by
  dsimp
  constructor
  · ring
  · field_simp
    ring

theorem newScale (B Q b F t c : ℚ) (hB : B = 2*b) (hF : F = b*Q)
    (hb : 0 < b) (hq : 0 < Q) (a j : ℕ) :
    (2*Q*F^(a+j)) * (c/Q*(b*t/(B*F^j))) = c*F^a*t := by
  rw [hB, hF, pow_add]
  field_simp

theorem oddCost (b j : ℕ) :
    (2*b)^(j+1) = 2^j * (2*b*b^j) := by
  rw [pow_succ, mul_pow]
  ring

#print axioms leftFactor
#print axioms firstTerms
#print axioms hankel
#print axioms branch
#print axioms minors
#print axioms modStep
#print axioms solve
#print axioms pairSolve
#print axioms newScale
#print axioms oddCost

end BOC.HeightFlex
