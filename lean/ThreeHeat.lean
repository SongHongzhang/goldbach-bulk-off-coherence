import Mathlib

namespace BOC.ThreeHeat

open Finset

theorem positive {x : ℝ} (hx : 0 < x) (hs : x ≤ 1/16) :
    0 < x*(1-8*x+9*x^2) := by
  apply mul_pos hx
  nlinarith [sq_nonneg x]

theorem layer {x : ℝ} (hx : 0 < x) (hs : x ≤ 1/16) (u : ℝ) :
    let c := (1-u*(12*x^2-18*x^3))/(x*(1-8*x+9*x^2))
    c*x + (12*u-8*c)*x^2 + (9*c-18*u)*x^3 = 1 := by
  dsimp
  have h := div_mul_cancel₀ (1-u*(12*x^2-18*x^3)) (positive hx hs).ne'
  linear_combination h

theorem diagonal (c u a : ℝ) :
    c/a + (12*u-8*c)/(2*a) + (9*c-18*u)/(3*a) = 0 := by
  ring

theorem pole {a : ℝ} (ha : a ≠ 0) (c t : ℝ) :
    let u := t*a^2
    c/a^2 + (12*u-8*c)/(2*a)^2 + (9*c-18*u)/(3*a)^2 = t := by
  dsimp
  field_simp
  ring

theorem repeated {ι : Type*} (s : Finset ι) (J : Finset ℕ)
    (γ : ι → ℝ) (b : ι → ℂ) (c : ℕ → ℂ) (z : ℕ → ℝ → ℂ)
    (h : ∑ j ∈ J, c j = 0) (hz : ∀ j ∈ J, z j 0 = 1) :
    ∑ i ∈ s, ∑ k ∈ s, b i * star (b k) * (∑ j ∈ J, c j*z j (γ i-γ k)) =
    ∑ i ∈ s, ∑ k ∈ s with γ k ≠ γ i,
      b i * star (b k) * (∑ j ∈ J, c j*z j (γ i-γ k)) := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases e : γ k = γ i
  · simp only [e, sub_self, ne_eq, not_true_eq_false, ite_false]
    have eq : ∑ j ∈ J, c j*z j 0 = ∑ j ∈ J, c j :=
      sum_congr rfl fun j hj => by rw [hz j hj, mul_one]
    rw [eq, h, mul_zero]
  · rw [ite_eq_left e]

theorem two {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/16) :
    0 ≤ 1-8*x+9*x^2 ∧ 1-8*x+9*x^2 ≤ 1 := by
  constructor <;> nlinarith

theorem reverse {X Y E F C : ℝ}
    (h : |X-Y-E| ≤ F) (g : -C ≤ X) : -C-E-F ≤ Y := by
  linarith [(abs_le.mp h).2]

end BOC.ThreeHeat
#print axioms BOC.ThreeHeat.positive
#print axioms BOC.ThreeHeat.layer
#print axioms BOC.ThreeHeat.diagonal
#print axioms BOC.ThreeHeat.pole
#print axioms BOC.ThreeHeat.repeated
#print axioms BOC.ThreeHeat.two
#print axioms BOC.ThreeHeat.reverse
