import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightHoleSample

theorem absorb (v M c u : ℝ) (h : v ≤ M*(c+u*v))
    (hv : 0 ≤ v) (hu : 2*M*u ≤ 1) : v ≤ 2*M*c := by
  nlinarith [mul_le_mul_of_nonneg_right hu hv]

theorem nearby (a b c x t : ℝ)
    (h : -t ≤ a-b ∧ a-b ≤ t) (k : -t ≤ b-c ∧ b-c ≤ t)
    (h₁ : x = a-c) : -2*t ≤ x ∧ x ≤ 2*t := by
  constructor <;> linarith

theorem layerBudget (U E a b : ℝ) (h : 2*E ≤ U) (k : a ≤ E)
    (j : b ≥ U-E) : a ≤ b := by linarith

theorem powerBudget (g A d : ℕ) (h : A = 200*g+100)
    (k : d ≤ 42*g) :
    4*(4+3*d) < 3*A ∧ 2*d+60 < A := by omega

theorem evenStep (s t b : ℤ) (ht : t%2=1) (hb : b=s%2) :
    2 ∣ s-b*t := by
  have : t=2*(t/2)+1 := by omega
  have : b=0 ∨ b=1 := by omega
  rcases this with rfl | rfl <;> simp <;> omega

theorem digit (r s t b c q : ℤ)
    (h : 1-r=q*s) (k : s-b*t=2*c) :
    1-(r+b*(q*t))=(2*q)*c := by
  nlinarith [congrArg (fun z => q*z) k]

theorem jointLeft {ι : Type} [Fintype ι] (d b w : ι → ℤ) (x : ℤ)
    (hd : ∀ i, w i = d i*x) (h : ∑ i, b i*d i=1) :
    ∑ i, b i*w i=x := by
  simp_rw [hd,← mul_assoc,← Finset.sum_mul,h,one_mul]

theorem productBound (M L B D : ℝ) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hd : D ≤ L) : M*B*D ≤ M*B*L :=
  mul_le_mul_of_nonneg_left hd (mul_nonneg hm hb)

#print axioms absorb
#print axioms nearby
#print axioms layerBudget
#print axioms powerBudget
#print axioms evenStep
#print axioms digit
#print axioms jointLeft
#print axioms productBound

end BOC.HeightHoleSample
