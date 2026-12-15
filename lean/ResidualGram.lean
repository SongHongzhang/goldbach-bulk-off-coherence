import Mathlib

namespace BOC.ResidualGram
open Finset
open scoped RealInnerProductSpace

theorem remove {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y a b : V) (ha : ⟪x-a,b⟫ = 0) (hb : ⟪a,y-b⟫ = 0) :
    ⟪x-a,y-b⟫ = ⟪x,y⟫ - ⟪a,b⟫ := by
  simp only [inner_sub_left, inner_sub_right] at *
  linarith

theorem saved {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : V) (m : ℝ) (ha : ‖a‖^2 ≤ m) (hb : ‖b‖^2 ≤ m) :
    |⟪a,b⟫| ≤ m := by
  apply (abs_real_inner_le_norm a b).trans
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem rowCost {ι : Type*} (s : Finset ι) (f : ι → ℝ) (m : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ m) :
    ∑ i ∈ s, (f i)^2 ≤ s.card * m^2 := by
  calc
    _ ≤ ∑ _i ∈ s, m^2 := by
      apply sum_le_sum
      intro i hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
    _ = _ := by simp

theorem mass {ι : Type*} (s : Finset ι) (v d : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (h : ∀ i ∈ s, t ≤ |d i|) :
    t^2 * ∑ i ∈ s, (v i)^2 ≤ ∑ i ∈ s, (d i*v i)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_pow, ← sq_abs (d i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (h i hi) 2) (sq_nonneg _)

theorem sample {ι : Type*} (s : Finset ι) (p d : ι → ℝ) (a : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hm : ∑ i ∈ s, p i*d i = a) :
    ∑ i ∈ s, p i * (d i - a)^2 = ∑ i ∈ s, p i*(d i)^2 - a^2 := by
  calc
    _ = ∑ i ∈ s, (p i*(d i)^2 - p i*d i*(2*a) + p i*a^2) := by
      apply sum_congr rfl
      intros
      ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib, ← sum_mul, ← sum_mul, hp, hm]; ring

theorem linked (x y m u : ℝ) (hx : |x| ≤ m) (hy : |y| ≤ u) :
    |x*y| ≤ m*u := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

end BOC.ResidualGram
#print axioms BOC.ResidualGram.remove
#print axioms BOC.ResidualGram.saved
#print axioms BOC.ResidualGram.rowCost
#print axioms BOC.ResidualGram.mass
#print axioms BOC.ResidualGram.sample
#print axioms BOC.ResidualGram.linked
