import Mathlib

namespace BOC.AxisTail

open Finset

theorem large (a b : ℂ) : a - a*b = a*(1-b) := by ring

theorem cancel (a b c d : ℂ) :
    (a-b)*(c-d) - a*c = b*d - (a*d+b*c) := by ring

theorem weight {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    2 * ∑ i ∈ s, (a i)^2*(b i)^2 ≤
      (∑ i ∈ s, (a i)^4) + ∑ i ∈ s, (b i)^4 := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg ((a i)^2-(b i)^2)]

theorem weightedDiag {ι : Type*} (s : Finset ι) (a : ι → ℝ) (m : ℝ)
    (h : ∀ i ∈ s, |a i| ≤ m) :
    ∑ i ∈ s, a i ^ 2 ≤ m * ∑ i ∈ s, |a i| := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

theorem emptyProduct (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (d*e = 1) ↔ (d=1 ∧ e=1) := by
  have := Nat.le_mul_of_pos_right d he
  have := Nat.le_mul_of_pos_left e hd
  constructor
  · omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem row {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (d : ι → ℕ) (e : κ → ℕ)
    (f : ℕ → ℂ) (h : ∀ x y, f (x*y) = f x * f y) :
    (∑ i ∈ s, a i * f (d i)) * (∑ j ∈ t, b j * f (e j)) =
      ∑ i ∈ s, ∑ j ∈ t, a i * b j * f (d i * e j) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [h]
  ring

theorem removeShort (p m q t : ℝ) :
    (p-m)*(q-t) = p*q - p*t - m*q + m*t := by ring

end BOC.AxisTail
#print axioms BOC.AxisTail.large
#print axioms BOC.AxisTail.cancel
#print axioms BOC.AxisTail.weight
#print axioms BOC.AxisTail.weightedDiag
#print axioms BOC.AxisTail.emptyProduct
#print axioms BOC.AxisTail.row
#print axioms BOC.AxisTail.removeShort
