import Mathlib

namespace BOC.BitSlice

theorem weighted {ι : Type*} (s : Finset ι) (a x y : ι → ℝ) :
    (∑ i ∈ s, |a i| * ((x i + Real.sign (a i) * y i)^2 -
                         (x i - Real.sign (a i) * y i)^2)) =
      4 * ∑ i ∈ s, a i * x i * y i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (a i) 0 with h|h|h
  · rw [abs_of_neg h, Real.sign_of_neg h]
    ring
  · simp [h]
  · rw [abs_of_pos h, Real.sign_of_pos h]
    ring

variable {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]

theorem invol (P : Matrix ι ι ℤ) (h : P * P = P) :
    (P + P - 1) * (P + P - 1) = 1 := by
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, h]
  abel

theorem common (P : Matrix ι ι ℤ) (F : Matrix ι κ ℤ)
    (Y : ρ → Matrix ι κ ℤ) (h : P * F = F) (k : ∀ t, P * Y t = 0) (t : ρ) :
    (P + P - 1) * (F + Y t) = F - Y t := by
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, h, k]
  abel

omit [DecidableEq ι] in
theorem project [Fintype ρ] [DecidableEq ρ]
    (C : Matrix ι ρ ℤ) (D : Matrix ρ ι ℤ) (h : D*C = 1) :
    C*D*(C*D) = C*D := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc C D C, h, Matrix.mul_one]

omit [DecidableEq ι] in
theorem recover [Fintype ρ] (C : Matrix ι ρ ℤ) (D : Matrix ρ ι ℤ)
    (F : Matrix ι κ ℤ) (h : C*(D*F) = F) : C*D*F = F := by
  rw [Matrix.mul_assoc, h]

omit [DecidableEq ι] in
theorem kill [Fintype ρ] (C : Matrix ι ρ ℤ) (D : Matrix ρ ι ℤ)
    (Y : Matrix ι κ ℤ) (h : D*Y = 0) : C*D*Y = 0 := by
  rw [Matrix.mul_assoc, h, Matrix.mul_zero]

theorem pair (x u y : ℤ) : (x+u) + (x-u) - (x+y) = x-y := by ring

theorem collision {a b c d : ℤ} (h : a+b=c+d) : a=c+d-b := by omega

#print axioms weighted
#print axioms invol
#print axioms common
#print axioms project
#print axioms recover
#print axioms kill
#print axioms pair
#print axioms collision
end BOC.BitSlice
