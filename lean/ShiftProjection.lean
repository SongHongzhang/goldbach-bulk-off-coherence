import Mathlib

open Finset

namespace BOC.ShiftProjection

variable {ι : Type*}

/-- Collision and noncollision factors after normalizing by the squared mean. -/
theorem localPair {p : ℝ} (hp : 3 ≤ p) :
    ((p-2)/(p-1)) / ((p-2)/(p-1))^2 = 1 + 1/(p-2) ∧
    ((p-3)/(p-1)) / ((p-2)/(p-1))^2 = 1 - (1/(p-2))^2 ∧
    0 ≤ 1 - (1/(p-2))^2 := by
  have h : 0 < p-2 := by linarith
  have k : 0 < p-1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · have h' : 1 / (p - 2) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
    nlinarith [show 0 < 1 / (p - 2) by positivity]

/-- Product of local factors with large primes minus the restricted product.
The right side keeps only terms containing at least one large prime. -/
theorem productTail (s t : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 1 ≤ b i) (hab : ∀ i, a i ≤ b i) :
    (∏ i ∈ s, a i) * ((∏ i ∈ t, a i) - 1) ≤
    (∏ i ∈ s, b i) * ((∏ i ∈ t, b i) - 1) := by
  have aux (u : Finset ι) : (∏ i ∈ u, a i) ≤ ∏ i ∈ u, b i :=
    prod_le_prod₀ (fun i _ => ha i) (fun i _ => hab i)
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (aux t) 1)
      (prod_nonneg fun i _ => ha i))
    (mul_le_mul_of_nonneg_right (aux s)
      (sub_nonneg.mpr (one_le_prod₀ fun i _ => hb i)))

/-- Mean-square projection identity under the conditional mean hypothesis. -/
theorem projection {κ : Type*} (s : Finset ι) (t : Finset κ) (x : ι → κ → ℝ) (y : ι → ℝ)
    (h : ∀ i ∈ s, (∑ j ∈ t, x i j) = t.card * y i) :
    (∑ i ∈ s, ∑ j ∈ t, (x i j - y i)^2) =
    (∑ i ∈ s, ∑ j ∈ t, (x i j)^2) - t.card * (∑ i ∈ s, (y i)^2) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    h i hi, sum_const, nsmul_eq_mul]
  ring

/-- Pairing the two opposite translations gives a product of differences. -/
theorem shift [Fintype ι] (σ : Equiv.Perm ι) (x y : ι → ℝ) :
    (∑ i, x i * (2 * y i - y (σ i) - y (σ.symm i))) =
    ∑ i, (x i - x (σ i)) * (y i - y (σ i)) := by
  have h := Equiv.sum_comp σ (fun i => x i * y (σ.symm i))
  have k := Equiv.sum_comp σ (fun i => x i * y i)
  simp only [Equiv.symm_apply_apply] at h
  simp only [mul_sub, sub_mul, sum_sub_distrib, k, h, show ∀ i, x i * (2 * y i) =
    2 * (x i * y i) from fun i => by ring, ← mul_sum]
  ring

/-- The input variables can be differences on a single translated edge. -/
theorem split (u e o : ℝ) :
    (u+e+o)*(u+e-o) - u^2 = e^2 - o^2 + 2*u*e := by ring

end BOC.ShiftProjection

#print axioms BOC.ShiftProjection.localPair
#print axioms BOC.ShiftProjection.productTail
#print axioms BOC.ShiftProjection.projection
#print axioms BOC.ShiftProjection.shift
#print axioms BOC.ShiftProjection.split
