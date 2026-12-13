import Mathlib

open Finset ComplexConjugate

namespace BOC.ArcLift

/-- A dual norm bound for the selected characters implies the primal bound.
    Square roots of the sieve majorant are incorporated in the matrix. -/
theorem dual {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (U : ι → κ → ℂ) (f : κ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ z : ι → ℂ, ∑ j ∈ T, ‖∑ i ∈ S, z i * U i j‖ ^ 2 ≤
        B * ∑ i ∈ S, ‖z i‖ ^ 2) :
    ∑ i ∈ S, ‖∑ j ∈ T, U i j * f j‖ ^ 2 ≤ B * ∑ j ∈ T, ‖f j‖ ^ 2 := by
  let y := fun i => ∑ j ∈ T, U i j * f j
  let b := fun j => ∑ i ∈ S, conj (y i) * U i j
  let D := ∑ i ∈ S, ‖y i‖ ^ 2
  have hd : 0 ≤ D := sum_nonneg fun i _ => sq_nonneg _
  have key : (D : ℂ) = ∑ j ∈ T, b j * f j := by
    dsimp only [D, b]
    rw [Complex.ofReal_sum]
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    simp_rw [mul_assoc, ← mul_sum]
    rfl
  have hn : D ≤ ∑ j ∈ T, ‖b j‖ * ‖f j‖ := by
    have e := norm_sum_le T (fun j => b j * f j)
    rw [← key, Complex.norm_real, Real.norm_of_nonneg hd] at e
    simpa only [norm_mul] using e
  have hb : ∑ j ∈ T, ‖b j‖ ^ 2 ≤ B * D := by
    simpa only [RCLike.norm_conj] using h (fun i => conj (y i))
  have hs : D^2 ≤ B * D * ∑ j ∈ T, ‖f j‖ ^ 2 :=
    (pow_le_pow_left₀ hd hn 2).trans <|
      (sum_mul_sq_le_sq_mul_sq T (fun j => ‖b j‖) (fun j => ‖f j‖)).trans <|
        mul_le_mul_of_nonneg_right hb (sum_nonneg fun j _ => sq_nonneg _)
  change D ≤ B * ∑ j ∈ T, ‖f j‖ ^ 2
  rcases hd.eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg hB (sum_nonneg fun j _ => sq_nonneg _)
  · apply le_of_mul_le_mul_left _ hp
    rw [sq] at hs
    convert hs using 1
    ring

theorem gap {d a b u v j R : ℕ} (ho : Odd d)
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < R)
    (ha : d ∣ u*a) (hb : d ∣ v*b) (eq : b = a + 2^j * R) :
    d ≤ u*v*R := by
  have h1 : d ∣ u*v*a := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left ha _
  have h2 : d ∣ u*v*b := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hb _
  rw [eq, mul_add, Nat.dvd_add_right h1, mul_comm (2^j), ← mul_assoc] at h2
  exact Nat.le_of_dvd (by positivity) (((Nat.coprime_two_right.mpr ho).pow_right j).dvd_of_dvd_mul_right h2)

theorem sparse {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (w : κ → ℝ) (A : ι → κ → ℝ) (N : ℝ)
    (hw : ∀ j ∈ T, 0 ≤ w j) (h : ∀ j ∈ T, ∑ i ∈ S, A i j ≤ N) :
    ∑ i ∈ S, ∑ j ∈ T, A i j * w j ≤ N * ∑ j ∈ T, w j := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h j hj) (hw j hj)

end BOC.ArcLift

#print axioms BOC.ArcLift.dual
#print axioms BOC.ArcLift.gap
#print axioms BOC.ArcLift.sparse
