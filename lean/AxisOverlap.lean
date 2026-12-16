import Mathlib

namespace BOC.AxisOverlap

theorem gram {b t : ℝ} (h : b^2 ≤ t) (g : b^2 ≤ (159/41)*(200/41-t)) :
    b^2 ≤ 159/41 := by linarith

theorem cross {b : ℝ} (h : b^2 ≤ 159/41) : 103/100 ≤ 3-b := by
  nlinarith [sq_nonneg (b - 197/100)]

theorem strip (x y : ℝ) : x*(x+y) = x^2 + x*y := by ring

theorem envelope {f a k t z : ℝ} (hf : 0 ≤ f) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (ht : 0 < t) (hz : z^2 ≤ k*f*a) :
    z^2 ≤ min f (t*a) * (k*a+k*f/t) := by
  rcases le_total f (t*a) with h|h
  · rw [min_eq_left h, mul_add]
    exact hz.trans (by nlinarith [show 0 ≤ f * (k*f/t) by positivity])
  · rw [min_eq_right h, mul_add]
    have he : t*a*(k*f/t) = k*f*a := by field_simp
    rw [he]
    exact hz.trans (le_add_of_nonneg_left (by positivity))

theorem linear {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : z^2 ≤ u*v) :
    26*z ≤ 169*u + v := by
  by_contra! h
  nlinarith [sq_nonneg (169*u-v), mul_pos (sub_pos.mpr h)
    (show 0 < 26*z + (169*u+v) by linarith)]

theorem saving {z v u : ℝ} (hz : 103/100*(2/5) ≤ z)
    (hv : v ≤ (122/25*(1 + 2*(203/250) + 2*(2/5)/3)-1)*(2/5))
    (h : 26*z ≤ 169*u + v) : 4/125 < u := by linarith

theorem cancel (x y : ℝ) : |x-y| = x+y-2*min x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem loss {x y u s : ℝ} (hu : 4/125*s ≤ u) :
    x+y-2*u ≤ x+y-8/125*s := by linarith

#print axioms gram
#print axioms cross
#print axioms strip
#print axioms envelope
#print axioms linear
#print axioms saving
#print axioms cancel
#print axioms loss

end BOC.AxisOverlap
