import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightBlindList

theorem derivPair (a b x : ℝ) :
    a*b*x^2+b*a*x^2=2*a*b*x^2 := by ring

theorem rowSquare (a b : ℝ) (h : a^2+b^2≤1) (u v t : ℝ)
    (hu : u≤t) (hv : v≤t) (ht : 0≤t) :
    u*a^2+v*b^2≤t := by
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg a),
    mul_le_mul_of_nonneg_right hv (sq_nonneg b),
    mul_le_mul_of_nonneg_left h ht]

theorem centred (p a b : ℝ) :
    p*(a-(p*a+(1-p)*b))+(1-p)*(b-(p*a+(1-p)*b))=0 := by ring

theorem gain (w v x r : ℝ) (hw : 0<w)
    (hh : (v-w)*w≤x*r^2*w) : v≤w+x*r^2 := by
  have := (mul_le_mul_iff_left₀ hw).mp hh
  linarith

theorem telescope (v w r : ℝ) (p k : ℕ)
    (h : v ≤ w+p*r^2) (g : w ≤ k*p*r^2) :
    v ≤ (k+1:ℝ)*p*r^2 := by linarith

theorem thresholdProduct (a b : ℝ) :
    (2*a-1)*(2*b-1)=4*a*b-2*a-2*b+1 := by ring

theorem bilinearError (a b c d : ℝ) :
    a*b-c*d=(a-c)*b+c*(b-d) := by ring

theorem pairCount (x y i j : ℝ) :
    (x*i)*(y*j)=(x*y)*(i*j) := by ring

theorem clipGrid (x a b : ℝ) (h : x ≤ a+b) (g : a-b≤x) :
    2*x-1-(2*a-1) ≤ 2*b ∧ 2*a-1-(2*x-1) ≤ 2*b := by
  constructor <;> linarith

#print axioms derivPair
#print axioms rowSquare
#print axioms centred
#print axioms gain
#print axioms telescope
#print axioms thresholdProduct
#print axioms bilinearError
#print axioms pairCount
#print axioms clipGrid

end BOC.HeightBlindList
