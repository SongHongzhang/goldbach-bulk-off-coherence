import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPrimeBlocks

theorem divisible (M j t : ℕ) (h : j ∣ M) : j ∣ M*t+j :=
  dvd_add (dvd_mul_of_dvd_left h t) (dvd_refl _)

theorem gap (x y m r : ℤ) (h : x ≤ m+1) (k : m+2*r+2 ≤ y)
    (i j : ℤ) (hi : i ≤ r) (hj : -r ≤ j) : x+i < y+j := by omega

theorem positiveStart (M x : ℕ) (h : M ≤ x) (hM : 0 < M) :
    1 ≤ x/M ∧ x < (x/M+1)*M := by
  refine ⟨(Nat.le_div_iff_mul_le hM).mpr (by simpa), ?_⟩
  by_contra! hx
  have := (Nat.le_div_iff_mul_le hM).mpr hx
  omega

theorem oddTop (t : ℤ) (ht : 3 < t) :
    (t%3=0 ∧ t≠3) ∨ ((t+2)%3=0 ∧ t+2≠3) ∨
    ((t+4)%3=0 ∧ t+4≠3) := by omega

theorem pack (L : ℕ) :
    2*(L/5) + (L%5+1)/2 = (2*L+4)/5 := by omega

theorem reflected (x y : ℝ) :
    (x-y)^2+(x+y)^2 = 2*(x^2+y^2) := by ring

theorem combine (D T S A B H W : ℝ) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (ha : W*D ≤ A*S)
    (hb : T ≤ B*H*W*D) : T ≤ B*H*A*S := by
  have h := mul_le_mul_of_nonneg_left ha (mul_nonneg hB hH)
  nlinarith

#print axioms divisible
#print axioms gap
#print axioms positiveStart
#print axioms oddTop
#print axioms pack
#print axioms reflected
#print axioms combine

end BOC.HeightPrimeBlocks
