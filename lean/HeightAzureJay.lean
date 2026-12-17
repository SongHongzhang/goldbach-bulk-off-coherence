import Mathlib

namespace BOC.HeightAzureJay

theorem kernel (u : ℝ) : 2*(1-u)-(1-u^2)=(1-u)^2 := by ring

theorem gap (a b : ℝ) (h : a = 1) (g : b = -1) : 2*a-b = 3 := by linarith

theorem mix (y z : ℝ) (hy : 0 < y) (hz : 0 < z) (h : z < y) :
    (3-z)/(y*(y-z))*y - (3-y)/(z*(y-z))*z = 1 ∧
    (3-z)/(y*(y-z))*y^2 - (3-y)/(z*(y-z))*z^2 = 3 := by
  have hn : 0 < y-z := by linarith
  constructor <;> field_simp <;> ring

theorem cost (a y t k : ℝ) (hk : 0 ≤ k) (h : k*y^2 ≤ t) :
    k*a*y^2 ≤ max a 0 * t := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    nlinarith [mul_le_mul_of_nonneg_left h ha]
  · rw [max_eq_right (by linarith)]
    have hh : 0 ≤ k*y^2 := mul_nonneg (by assumption) (sq_nonneg _)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hh]

theorem slack (r s u v d : ℝ) (_hr : 0 < r) (hs : 0 ≤ s)
    (hu : v + r*d ≤ r*u) (_hv : 0 ≤ s*v) :
    0 ≤ s*(r*u-v-r*d) := mul_nonneg hs (by linarith)

theorem loss (u t : ℝ) (h : 0 ≤ u) (ht : u ≤ t) (hu : u ≤ 1) :
    u^2 ≤ t := by nlinarith

#print axioms kernel
#print axioms gap
#print axioms mix
#print axioms cost
#print axioms slack
#print axioms loss

end BOC.HeightAzureJay
