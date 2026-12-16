import Mathlib

namespace BOC.HeightSpurfowl

theorem gap (x d : ℝ) :
    0 ≤ (|x-d|+|d|-|x-2*d|)/2 ∧ (|x-d|+|d|-|x-2*d|)/2 ≤ |x|/2 := by
  have h := abs_sub (x-d) d
  rw [show x-d-d=x-2*d by ring] at h
  have h₁ := abs_add_le x (x-2*d)
  have h₂ := abs_sub x (x-2*d)
  rw [show x+(x-2*d)=2*(x-d) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁
  rw [show x-(x-2*d)=2*d by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h₂
  constructor <;> linarith

theorem curve (a z : ℝ) :
    (2*a+1)*z+|z|=max (2*a*z) (2*(a+1)*z) := by
  rcases le_total z 0 with h | h
  · rw [abs_of_nonpos h, max_eq_left (by linarith : 2*(a+1)*z ≤ 2*a*z)]
    ring
  · rw [abs_of_nonneg h, max_eq_right (by linarith : 2*a*z ≤ 2*(a+1)*z)]
    ring

theorem inverse (z : ℝ) :
    min ((3*z+|z|)/2) ((3*z+|z|)/4) = z := by
  rcases le_total z 0 with h | h
  · rw [abs_of_nonpos h, min_eq_left (by linarith : (3*z+-z)/2 ≤ (3*z+-z)/4)]
    ring
  · rw [abs_of_nonneg h, min_eq_right (by linarith : (3*z+z)/4 ≤ (3*z+z)/2)]
    ring

theorem inverseCost (x y : ℝ) (h : x ≤ y) :
    0 ≤ min (y/2) (y/4)-min (x/2) (x/4) ∧
    min (y/2) (y/4)-min (x/2) (x/4) ≤ (y-x)/2 := by
  rw [min_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem dualDifference (a z : ℝ) :
    ((2*a+1)*z+|z|)-((2*a+1)*(-z)+|-z|) = 2*(2*a+1)*z := by
  rw [abs_neg]
  ring

theorem centerShift (p q u v : ℝ) :
    p-u+v-(p+q)/2 = (p-q)/2-(u-v) := by ring

theorem twoScales (s p a b : ℝ) (h : s = a+b) :
    (s-p)+p = a+b := by linarith

#print axioms gap
#print axioms curve
#print axioms inverse
#print axioms inverseCost
#print axioms dualDifference
#print axioms centerShift
#print axioms twoScales

end BOC.HeightSpurfowl
