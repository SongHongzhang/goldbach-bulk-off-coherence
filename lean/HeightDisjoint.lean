import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightDisjoint

theorem oddEnd (x y : ℤ) (hx : x ≠ 0) (hy : y = 2*x ∨ 4*x ≤ y)
    (hp : 0 ≤ x) : 2*y ≠ 3*x := by omega

theorem evenEnd (x y : ℤ) (hp : 0 < x) (hy : 2*x ≤ y) :
    3*y ≠ 2*x ∧ 2*y ≠ 3*x := by omega

theorem fourTerms (x y z t : ℝ) :
    (x-y)*(z-t) = x*z-y*z-x*t+y*t := by ring

theorem squareControl (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem traceZero (I : Type) (S : Finset I) (v : I → ℝ) (a : ℝ)
    (h : ∑ i ∈ S, v i = S.card*a) :
    ∑ i ∈ S, (v i-a)=0 := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,h,sub_self]

theorem fourth (I : Type) (S : Finset I) (v : I → ℝ) (c : ℝ) :
    2*c*(∑ i ∈ S, (v i)^2) ≤ (∑ i ∈ S, (v i)^4) + S.card*c^2 := by
  have h : (∑ i ∈ S, 2*c*(v i)^2) ≤ ∑ i ∈ S, ((v i)^4+c^2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (v i^2-c)]
  simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul] using h

theorem quadraticRemainder (x : ℝ) (h : -(1/2) ≤ x) :
    0 ≤ 1/(1+x) - (1-x) ∧ 1/(1+x) - (1-x) ≤ 2*x^2 := by
  have hp : 0 < 1+x := by linarith
  rw [show 1/(1+x)-(1-x)=x^2/(1+x) by field_simp; ring]
  refine ⟨div_nonneg (sq_nonneg x) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem cancel (x y c a b : ℝ) :
    ((x+c+a)-(y+c+b)) - (x-y) = a-b := by ring

theorem transmit (j l c : ℝ) (h : l = -2*j/c) (hc : 0 < c)
    (hl : l ≤ 1/(1152*c)) : -(1/2304 : ℝ) ≤ j := by
  rw [h] at hl
  field_simp at hl
  linarith

#print axioms oddEnd
#print axioms evenEnd
#print axioms fourTerms
#print axioms squareControl
#print axioms traceZero
#print axioms fourth
#print axioms quadraticRemainder
#print axioms cancel
#print axioms transmit

end BOC.HeightDisjoint
