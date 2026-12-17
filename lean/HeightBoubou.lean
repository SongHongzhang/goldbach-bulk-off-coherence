import Mathlib

namespace BOC.HeightBoubou

open Finset

theorem nearest (u v w : ℝ) (a : u ≤ v) (b : min u v ≤ w) : u ≤ w := by
  rwa [min_eq_left a] at b

theorem powers (n : ℕ) :
    ∑ i ∈ range n, (2 * i + 1) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem weighted {ι : Type*} (s : Finset ι) (b t : ι → ℝ)
    (h : ∀ i ∈ s, t i ≤ b i) (g : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, t i * b i ≤ ∑ i ∈ s, (b i)^2 := by
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [g i hi,h i hi]

theorem threshold (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ w) :
    y^2 ≤ w*y := by nlinarith

theorem average {ι : Type*} (s : Finset ι) (b : ι → ℝ) (n : ℝ)
    (h : ∀ i ∈ s, 0 ≤ b i) (hb : ∑ i ∈ s, b i ≤ n) :
    ∑ i ∈ s, (b i)^2 ≤ n^2 := by
  have g : ∀ i ∈ s, b i ≤ n := fun i hi =>
    (single_le_sum h hi).trans hb
  calc
   _ ≤ ∑ i ∈ s, n * b i := by
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [g i hi,h i hi]
   _ ≤ _ := by
    rw [← Finset.mul_sum]
    nlinarith [sum_nonneg h]

theorem halfMass (w : ℝ) : w*w-w^2/2 = w^2/2 := by ring

#print axioms nearest
#print axioms powers
#print axioms weighted
#print axioms threshold
#print axioms average
#print axioms halfMass

end BOC.HeightBoubou
