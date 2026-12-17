import Mathlib

namespace BOC.HeightVariedTit

noncomputable def f (t : ℝ) : ℝ := -18*(1-t)+40/3*(1-t^2)

theorem signs : f (1/2) = 1 ∧ f (1/4) = -1 := by norm_num [f]

theorem change (t u : ℝ) : f t - f u = (t-u)*(18-40/3*(t+u)) := by
  unfold f; ring

theorem lip (t u : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    |f t - f u| ≤ 18*|t-u| := by
  rw [change, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

theorem square (t u : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    |t^2-u^2| ≤ 2*|t-u| := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t+u)]
  nlinarith [abs_nonneg (t-u)]

theorem twice (x y z : ℝ) (h : y=x^2) (g : z=y^2) :
    -18*(1-y) + 40/3*(1-z) = f (x^2) := by rw [g,h]; rfl

theorem solve (a b : ℝ) (h : a/2+b*3/4 = 1) (g : a*3/4+b*15/16 = -1) :
    a = -18 ∧ b = 40/3 := by constructor <;> linarith

#print axioms signs
#print axioms change
#print axioms lip
#print axioms square
#print axioms twice
#print axioms solve

end BOC.HeightVariedTit
