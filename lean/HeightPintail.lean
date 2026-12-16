import Mathlib
namespace BOC.HeightPintail
open Finset

theorem vanish {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℂ)
    (w : ι → ℂ) (h : ∀ i ∈ s, f i i=1) :
    ∑ i ∈ s, w i * ∏ k ∈ s, (1-f k i) = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [prod_eq_zero hi (by rw [h i hi,sub_self]),mul_zero]

theorem normEnergy {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℂ) (w : ι → ℂ) :
    (∑ a ∈ t, star (∑ i ∈ s, w i * f i a) * (∑ i ∈ s, w i * f i a)) =
    ∑ i ∈ s, star (w i) * ∑ k ∈ s, w k * ∑ a ∈ t, star (f i a)*f k a := by
  simp only [star_sum, star_mul, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro a _
  ring

theorem ratio {l j : ℕ} (hj : j ≤ l) :
    (l.choose j:ℝ)^2 * j.factorial * (l-j).factorial^2 =
    (l.factorial:ℝ) * (l.choose j * (l-j).factorial:ℝ) := by
  have h : (l.choose j:ℝ)*j.factorial*(l-j).factorial=l.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  rw [← h]
  ring

theorem transfer {x y b t : ℝ} (ht : 0 < t)
    (h : b ≤ t*(x+y)) (g : y ≤ b/(2*t)) : b/(2*t) ≤ x := by
  rw [le_div_iff₀ (by positivity)] at g
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem productMoment {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (c : ℝ) (h : ∀ i ∈ s, |b i| ≤ c) :
    |∑ i ∈ s, a i*b i| ≤ (∑ i ∈ s, |a i|)*c := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem spread (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sqrt_nonneg (x+y),
    Real.sq_sqrt (add_nonneg hx hy),Real.sqrt_nonneg x,Real.sqrt_nonneg y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

#print axioms vanish
#print axioms normEnergy
#print axioms ratio
#print axioms transfer
#print axioms productMoment
#print axioms spread
end BOC.HeightPintail
