import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightRosyPipit

theorem mobiusWeight (q d m : ℝ) :
    m*(q*(d*m)⁻¹) = q*d⁻¹*(m*m⁻¹) := by
  rw [mul_inv_rev]
  ring

theorem zetaShift (z c a b : ℝ) (hz : z ≠ 0) :
    z*((a-b*c)/z-b*(1/z^2)*(-c*z))=a := by
  field_simp
  ring

theorem reflection (n s r : ℤ) : n-(r-s) = n+s-r ∧ n-(n-r)=r := by
  constructor <;> ring

theorem difference (a b c d : ℝ) :
    (a-b)*(c-d)=a*c+b*d-a*d-b*c := by ring

theorem split (a b : ℝ) :
    (a+b)^2+(a-b)^2=2*(a^2+b^2) ∧ (a+b)^2-(a-b)^2=4*a*b := by
  constructor <;> ring

theorem normalized (a b t : ℝ) (h : a+b ≠ 0) (h' : a+b=2*t) :
    (a-b)/(a+b)*t=(a-b)/2 := by
  have ht : t ≠ 0 := by intro hx; rw [hx,mul_zero] at h'; exact h h'
  rw [h']
  field_simp

theorem scaleBound (x t : ℝ) (hx : 0 ≤ x) (ht : x ≤ t) (h : t ≤ 1) :
    (1+x)^2-1 ≤ 3*t := by nlinarith [mul_le_mul_of_nonneg_left (ht.trans h) hx]

theorem transfer (j h e : ℝ) (h1 : -j=h+e) (h2 : h ≤ 1/2304)
    (h3 : e ≤ 1/2304) : -(1:ℝ)/1152 ≤ j := by linarith

#print axioms mobiusWeight
#print axioms zetaShift
#print axioms reflection
#print axioms difference
#print axioms split
#print axioms normalized
#print axioms scaleBound
#print axioms transfer

end BOC.HeightRosyPipit
