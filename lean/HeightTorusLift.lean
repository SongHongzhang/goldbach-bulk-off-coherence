import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightTorusLift

theorem rowRepair (b x h : ℤ) (y : ℤ) (hb : b*x = 1) (hh : h*x = 0) :
    (b-y*h)*x = 1 := by
  rw [sub_mul, mul_assoc, hh, hb]
  ring

theorem projectionBound (a c d t : ℝ) (hc : 0 < c) (ha : 0 ≤ a)
    (h : c*t ≤ d) (hu : 1 ≤ d+a*t) : c ≤ (c+a)*d := by
  nlinarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left hu hc.le]

theorem dualTail (a b c : ℝ) (ha : 0 < a) (hb : b ≤ 5*a/4)
    (hc : 3*a/4 ≤ c) : b/2 < c := by linarith

theorem smallInteger (z : ℤ) (h : (-1:ℝ) < z) (k : (z:ℝ) < 1) :
    z = 0 := by
  have p : -1 < z := by exact_mod_cast h
  have q : z < 1 := by exact_mod_cast k
  omega

theorem primePower (p d x : ℤ)
    (a b : ℤ) (ha : a = d*p*x) (hb : b = d*x) :
    a - b = d*((p-1)*x) := by rw [ha,hb]; ring

theorem flatPair (p t A B a b : ℝ) :
    (t*p*A-t*a-p*B+b) - (t*p*0-t*0-p*B+b) = t*(p*A-a) := by ring

theorem bezoutLift (k l d e z w : ℤ) (x δ η : ℝ)
    (h : k*d + l*e = 1) (hd : d*x = z + δ) (he : e*x = w + η) :
    x - (↑(k*z+l*w) : ℝ) = k*δ+l*η := by
  have a : (k:ℝ)*d + l*e = 1 := by exact_mod_cast h
  push_cast
  rw [← sub_eq_iff_eq_add'.mpr hd, ← sub_eq_iff_eq_add'.mpr he]
  nlinarith [congrArg (fun r => r*x) a]

#print axioms rowRepair
#print axioms projectionBound
#print axioms dualTail
#print axioms smallInteger
#print axioms primePower
#print axioms flatPair
#print axioms bezoutLift

end BOC.HeightTorusLift
