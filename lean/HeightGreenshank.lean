import Mathlib

namespace BOC.HeightGreenshank

theorem gap (a b : ℤ) : 2*(max a 0+max b 0-max (a+b) 0) =
    |a|+|b|-|a+b| := by simp only [abs_eq_max_neg]; omega

theorem branch (z : ℤ) :
    2*max z 0 = |z|+z := by simp only [abs_eq_max_neg]; omega

theorem stack (u z r : ℤ) (hu : 0 ≤ u) (hr : 0 ≤ r) (h : z-u ≤ r) :
    max z 0 ≤ r+2*u := by omega

theorem ceiling (c z : ℤ) (hc : 0 ≤ c) (h : c ≤ 1) :
    max c z ≤ max z 0+1 := by omega

theorem swap (a b : ℝ) (h : |a-b| ≤ 2) : |max a 0-max b 0| ≤ 2 := by
  rw [abs_le] at h ⊢
  rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb <;>
    (try rw [max_eq_left ha]) <;> (try rw [max_eq_right ha]) <;>
    (try rw [max_eq_left hb]) <;> (try rw [max_eq_right hb]) <;> constructor <;> linarith

theorem moment (s p : ℝ) (hs : 0 < s) (h : (3*s/4)^2 ≤ 3*s^2*p) :
    3/16 ≤ p := by
  by_contra! hp
  nlinarith [mul_pos (sq_pos_of_pos hs) (sub_pos.mpr hp)]

theorem splitTail : (3:ℚ)/16-1/16=1/8 := by norm_num

theorem gain (m s t p : ℝ) (hm : 0 ≤ m) (ht : s ≤ t)
    (hp : 0 ≤ p) : m*s*p ≤ m*t*p :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hm) hp

#print axioms gap
#print axioms branch
#print axioms stack
#print axioms ceiling
#print axioms swap
#print axioms moment
#print axioms splitTail
#print axioms gain

end BOC.HeightGreenshank
