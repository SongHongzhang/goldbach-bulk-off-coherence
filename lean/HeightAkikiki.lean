import Mathlib

namespace BOC.HeightAkikiki

open Finset

theorem unitFilter (z : ℂ) (k : ℕ) (h : z^k = 1) (hne : z ≠ 1) :
    ∑ j ∈ range k, z^j = 0 := by
  have g := geom_sum_mul z k
  rw [h, sub_self] at g
  exact (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr hne)

theorem paired (z : ℂ) (k j : ℕ) (hj : j ≤ k)
    (h : z^k = -1) : z^(k-j) * z^j = -1 := by
  rw [← pow_add, Nat.sub_add_cancel hj, h]

theorem momentGap (a b e : ℝ) (ha : e ≤ a) (hb : b ≤ e/2) :
    e/2 ≤ a-b := by linarith

theorem inverseSum {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (b d : ℝ)
    (hb : 0 ≤ b) (hd : 0 < d) (ha : ∀ j ∈ s, 0 < a j)
    (hp : ∀ j ∈ s, |p j| * a j ≤ b)
    (h : 1 ≤ 2 * ∑ j ∈ s, |p j|) (g : ∑ j ∈ s, (a j)⁻¹ ≤ 3 / d) :
    d ≤ 6 * b := by
  have aux : ∑ j ∈ s, |p j| ≤ b * ∑ j ∈ s, (a j)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (ha j hj)).mpr (hp j hj)
  have v : 1 ≤ 2 * (b * (3 / d)) :=
    h.trans (by gcongr; exact aux.trans (mul_le_mul_of_nonneg_left g hb))
  field_simp at v
  linarith

theorem cosineWeight (z : ℂ) (h : star z * z = 1) :
    star (1-z) * (1-z) = 2-z-star z := by
  rw [star_sub, star_one]
  linear_combination h

theorem normBoundary (u v a : ℝ) (h : |v| ≤ a) :
    |u+v| ≤ |u|+a := (abs_add_le u v).trans (by linarith)

#print axioms unitFilter
#print axioms paired
#print axioms momentGap
#print axioms inverseSum
#print axioms cosineWeight
#print axioms normBoundary

end BOC.HeightAkikiki
