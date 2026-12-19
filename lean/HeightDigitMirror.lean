import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightDigitMirror

theorem conjugate (w c x : ℤ) :
    w-(c-(w-x))=2*w-c-x := by ring

theorem borrow (a b p x y : ℤ) :
    (a + p*b)-(x+p*y)=(a-x+p)+p*(b-y-1) := by ring

theorem mixedTerm (r e u : ℝ) :
    (r-e-e+u)/4-(r-e)/4=(u-e)/4 := by ring

theorem tensorStep (a b c d : ℝ) :
    a*b-c*d=(a-c)*b+c*(b-d) := by ring

theorem exampleFive (a : ℝ) :
    ((-2*a)-4*a/15)/4-(-2*a)/4= -a/15 := by ring

theorem noise (i j z : ℝ) :
    i*j-(i*z)*(j*z)=i*j*(1-z^2) := by ring

theorem overlap (p : ℝ) (hp : 0<p) :
    1+(p-1)/p ≤ 2 := by
  field_simp
  linarith

theorem signRead (x y : ℤ) (hx : x=0 ∨ x=1 ∨ x= -1)
    (hy : y=0 ∨ y=1 ∨ y= -1) :
    (if x*y=1 then (1:ℤ) else 0)-(if x*y= -1 then 1 else 0)=x*y := by
  rcases hx with h|h|h <;> rcases hy with k|k|k <;> rw [h,k] <;> decide

theorem uniformError (a b c d e u : ℝ) (h : a-b≤u) (i : b-c≤u)
    (j : c-d≤u) (k : d-e≤u) : a-e≤4*u := by linarith

#print axioms conjugate
#print axioms borrow
#print axioms mixedTerm
#print axioms tensorStep
#print axioms exampleFive
#print axioms noise
#print axioms overlap
#print axioms signRead
#print axioms uniformError

end BOC.HeightDigitMirror
