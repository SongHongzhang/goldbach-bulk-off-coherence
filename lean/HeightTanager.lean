import Mathlib

namespace BOC.HeightTanager

open Finset

theorem floorCost {ι : Type*} (s : Finset ι) (b : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, t ≤ b i) (g : 0 ≤ t) :
    t * ∑ i ∈ s, b i ≤ ∑ i ∈ s, (b i)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  nlinarith [h i hi]

theorem upperCost {ι : Type*} (s : Finset ι) (b : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, b i ≤ t) (g : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, (b i)^2 ≤ t * ∑ i ∈ s, b i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  nlinarith [h i hi, g i hi]

theorem fill (x a p e : ℝ) (ha : 0 < a)
    (lo : x/a ≤ p) (hi : p ≤ x/a*(1+e)) :
    x ≤ a*p ∧ a*p ≤ x*(1+e) := by
  have h := (div_le_iff₀ ha).mp lo
  have g := mul_le_mul_of_nonneg_left hi ha.le
  rw [← mul_assoc, mul_div_cancel₀ _ ha.ne'] at g
  constructor <;> linarith

theorem triangle (a c d e : ℝ) (h : |a-c| ≤ e) (g : |c-d| ≤ e) :
    |a-d| ≤ 2*e := by
  linarith [abs_sub_le a c d]

theorem ceilingGap (x e : ℝ) (hx : 0 < x) (he : 0 ≤ e) :
    Real.log (x*(1+e)) - Real.log x ≤ e := by
  rw [Real.log_mul hx.ne' (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+e by positivity)]

#print axioms floorCost
#print axioms upperCost
#print axioms fill
#print axioms triangle
#print axioms ceilingGap

end BOC.HeightTanager
