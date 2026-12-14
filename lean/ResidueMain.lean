import Mathlib

open Finset
namespace BOC.ResidueMain

/-- A nontrivial scalar under a permutation forces cancellation. -/
theorem cancel {ι : Type*} [Fintype ι] (T : ι ≃ ι) (f : ι → ℂ)
    {z : ℂ} (hne : z ≠ 1) (h : ∀ i, f (T i) = z * f i) :
    ∑ i, f i = 0 := by
  have e : ∑ i, f (T i) = ∑ i, f i :=
    Fintype.sum_equiv T _ _ (fun _ => rfl)
  simp_rw [h] at e
  rw [← mul_sum] at e
  exact (mul_eq_zero.mp (show (z-1) * ∑ i, f i = 0 by
    rw [sub_mul, one_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- CRT after multiplying the two input phases and the output phase. -/
theorem crt {q D u v b a a' m r k : ℤ}
    (huv : q*u + D*v = 1 + D*q*r) (ha : a+a' = m+D*k) :
    b*q*u*(a+a') - b*m + b*D*v*m = D*q*b*(u*k+r*m) := by
  rw [ha]
  linear_combination b*m*huv

theorem pair {ι : Type*} (S : Finset ι) (x y : ι → ℂ) (A B : ℂ) :
    ∑ i ∈ S, (A-x i*B)*(A-y i*B) =
    S.card*A^2 - A*B*(∑ i ∈ S, (x i+y i)) + B^2*(∑ i ∈ S, x i*y i) := by
  calc
    _ = ∑ i ∈ S, (A^2 - A*B*(x i+y i) + B^2*(x i*y i)) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]

/-- Average any nonnegative divisor weights using a frequency bound for
one residue class. A zero row handles divisors not coprime to D. -/
theorem average {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (w : κ → ℝ) (f : ι → κ → ℝ) (g : κ → ℝ)
    (hw : ∀ j ∈ T, 0 ≤ w j)
    (hf : ∀ j ∈ T, ∑ i ∈ S, f i j ≤ g j) :
    ∑ i ∈ S, ∑ j ∈ T, f i j * w j ≤ ∑ j ∈ T, g j * w j := by
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hf j hj) (hw j hj)

end BOC.ResidueMain

#print axioms BOC.ResidueMain.cancel
#print axioms BOC.ResidueMain.crt
#print axioms BOC.ResidueMain.pair
#print axioms BOC.ResidueMain.average
