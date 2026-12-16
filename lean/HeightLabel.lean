import Mathlib

namespace BOC.HeightLabel
open Finset

theorem pair (a b : ℝ) :
    (1-a)*(1-b) = 1-a-b+a*b := by ring

theorem tilt (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x^3*y^3 / (x^4+y^4)^2 ≤ 1/x^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total x y with h|h
  · have h' : x^5 * y^3 ≤ y^5 * y^3 := by gcongr
    nlinarith [show 0 ≤ x^8 by positivity, show 0 ≤ x^4*y^4 by positivity]
  have h' : x^5 * y^3 ≤ x^5 * x^3 := by gcongr
  nlinarith [show 0 ≤ y^8 by positivity, show 0 ≤ x^4*y^4 by positivity]

variable {ι : Type*} [Fintype ι]

theorem one (μ d : ι → ℝ) (h : ∀ i, 0 < μ i) :
    ∑ i, μ i * (d i / μ i) = ∑ i, d i := by
  apply sum_congr rfl
  intro i _
  exact mul_div_cancel₀ _ (h i).ne'

theorem both (μ : ι → ℝ) (D : ι → ι → ℝ) (h : ∀ i, 0 < μ i) :
    ∑ i, ∑ j, μ i * μ j * (D i j / (μ i * μ j)) = ∑ i, ∑ j, D i j := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact mul_div_cancel₀ _ (mul_pos (h i) (h j)).ne'

theorem second (D : ι → ι → ℝ) (μ d u : ι → ℝ) (h : ∀ i, 0 < μ i)
    (hd : ∀ i j, 0 ≤ D i j) (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ i, ∑ j, D i j ≤ d i)
    (hw : ∀ i j, D i j / (μ i * μ j) ≤ u i) :
    ∑ i, ∑ j, μ i * μ j * (D i j / (μ i * μ j))^2 ≤ ∑ i, d i * u i := by
  apply sum_le_sum
  intro i _
  apply le_trans _ (mul_le_mul_of_nonneg_right (hs i) (hu i))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [sq, ← mul_assoc, mul_div_cancel₀ _ (mul_pos (h i) (h j)).ne']
  exact mul_le_mul_of_nonneg_left (hw i j) (hd i j)

theorem four (a b c d : ℝ) :
    (a-b-c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a+b), sq_nonneg (a+c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b+d), sq_nonneg (c+d)]

theorem tail (z l : ℝ) (hl : 0 < l) :
    |z - max (-l) (min l z)| ≤ z^2/l := by
  rw [le_div_iff₀ hl]
  rcases le_total z (-l) with a|a
  · rw [max_eq_left ((min_le_right _ _).trans a), abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show z+l ≤ 0 by linarith) (show z ≤ 0 by linarith)]
  rcases le_total z l with b|b
  · rw [min_eq_right b, max_eq_right a, sub_self, abs_zero, zero_mul]
    exact sq_nonneg _
  rw [min_eq_left b, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
  nlinarith [sq_nonneg (z-l)]

theorem budget (p v : ℝ) (hv : v ≤ (1/8192:ℝ)^2/4)
    (hp : p*(1/8192:ℝ)^2 ≤ v) : p ≤ 1/4 := by linarith

#print axioms pair
#print axioms tilt
#print axioms one
#print axioms both
#print axioms second
#print axioms four
#print axioms tail
#print axioms budget

end BOC.HeightLabel
