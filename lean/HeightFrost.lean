import Mathlib

namespace BOC.HeightFrost

open Finset

theorem difference {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ i, (a i - b i)^2 ≤ 2 * ((∑ i, (a i)^2) + ∑ i, (b i)^2) := by
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i + b i)]

theorem joinZero (i j v w : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hv : v = 0) (hw : w = 0) (h : i + j ≤ v + w) : j = 0 := by
  linarith

theorem maxRank (a b c d : ℕ) (eq : a + b = c + d)
    (hab : a = b) (hca : c ≤ a) (hda : d ≤ a) : d = a ∧ c = a := by
  omega

theorem indexCost (a r : ℕ) (p : ℝ) (hp : 0 ≤ p) (hr : 0 < (r : ℝ))
    (h : 2*r ≤ a) : -(a : ℝ) * (p/r) ≤ -2*p := by
  rw [← mul_div_assoc,div_le_iff₀ hr]
  have e : 2*(r : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right e hp]

theorem gaussian (t x y : ℝ) (ht : 0 ≤ t) (hx : 1 ≤ x) (hy : 2*t ≤ y) :
    Real.exp (-y*x) ≤ Real.exp (-t) * Real.exp (-t*x) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem shell {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (hb : ∑ i ∈ s, b i ≤ 1/2)
    (h : ∀ i ∈ s, a i ≤ u * b i) :
    ∑ i ∈ s, a i ≤ u/2 := by
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hb hu]

theorem removeTail (a b c ε p : ℝ) (hp : 0 < p)
    (h : (1-ε)/p ≤ a) (ht : b ≤ ε * ((1+ε)/p)) (hc : a-b ≤ c) :
    (1-2*ε-ε^2)/p ≤ c := by
  have e : (1-2*ε-ε^2)/p = (1-ε)/p - ε*((1+ε)/p) := by
    field_simp
    ring
  linarith

#print axioms difference
#print axioms joinZero
#print axioms maxRank
#print axioms indexCost
#print axioms gaussian
#print axioms shell
#print axioms removeTail

end BOC.HeightFrost
