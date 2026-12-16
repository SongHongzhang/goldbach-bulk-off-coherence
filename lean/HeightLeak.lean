import Mathlib

namespace BOC.HeightLeak

open Finset

noncomputable def split (x y c : ℝ) : ℝ := x/2 - c*y/4

theorem both (x y : ℝ) : split x y (-1) + split x y (-1) = x+y/2 := by
  unfold split
  ring

theorem one (x y : ℝ) : split x y 2 + split x y (-1) = x-y/4 := by
  unfold split
  ring

theorem excluded (x y : ℝ) : split x y 2 = (x-y)/2 := by
  unfold split
  ring

theorem allowed (x y : ℝ) : split x y (-1) = (x-y)/2 + 3*y/4 := by
  unfold split
  ring

theorem reflect (z w : ℂ) :
    (2 * z * star (z + w)).re = Complex.normSq (z + w) +
      Complex.normSq z - Complex.normSq w := by
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem variation {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (x y : ℝ) (h : ∀ i ∈ s, |u i - x * v i| ≤ y) :
    |∑ i ∈ s, u i - x * ∑ i ∈ s, v i| ≤ s.card * y := by
  rw [mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans (by simp))

theorem common (l k e x y : ℝ) (h : |x - y - k*l| ≤ e) :
    |split x y 2 - k*l/2| ≤ e/2 := by
  rw [excluded, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem budget (d : ℝ) (h : 1/100 < d) :
    1/1152 < d/2 := by linarith

#print axioms both
#print axioms one
#print axioms excluded
#print axioms allowed
#print axioms reflect
#print axioms variation
#print axioms common
#print axioms budget
end BOC.HeightLeak
