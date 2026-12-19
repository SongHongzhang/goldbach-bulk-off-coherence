import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightWindowInverse

theorem geometric (z : ℤ) (m : ℕ) :
    (1-z)*(∑ i ∈ Finset.range m, z^i) = 1-z^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem reciprocal {R : Type} [CommRing R] [IsDomain R]
    (a b c d f u v : R)
    (h : f*b*c=a*d) (hu : d*u=c) (hv : a*v=b)
    (hb : b ≠ 0) (hc : c ≠ 0) : f*u*v=1 := by
  apply mul_right_cancel₀ (mul_ne_zero hb hc)
  calc
    f*u*v*(b*c) = (f*b*c)*u*v := by ring
    _ = (a*v)*(d*u) := by rw [h]; ring
    _ = 1*(b*c) := by rw [hu,hv,one_mul]

theorem liftPeriod (p t : ℕ) (h : 1 ≤ p) (k : 1 ≤ t) :
    (p-1)*(t-1)+(p+t-1)=p*t := by
  cases p <;> cases t <;> try omega
  simp [Nat.succ_mul,Nat.mul_succ]
  omega

theorem windowCount (r Y n : ℝ) (h : 2*n ≤ r*Y) (hn : 0 < n) :
    n < r*(3*Y/4) := by nlinarith

theorem merge (a b d e y : ℤ) (h : a*d+b*e=1) :
    a*(d*y)+b*(e*y)=y := by
  rw [← mul_assoc,← mul_assoc,← add_mul,h,one_mul]

theorem smallProduct (p r B : ℕ) (hp : p ≤ B) (hr : r ≤ B) :
    p*r ≤ B^2 := by
  rw [pow_two]
  exact Nat.mul_le_mul hp hr

#print axioms geometric
#print axioms reciprocal
#print axioms liftPeriod
#print axioms windowCount
#print axioms merge
#print axioms smallProduct

end BOC.HeightWindowInverse
