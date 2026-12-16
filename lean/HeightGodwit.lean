import Mathlib

namespace BOC.HeightGodwit
open Finset

theorem lowerMask (x z t w : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (hw : 0 ≤ w) :
    w*t*(x-z) ≤ w*max (x-z) 0 := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  rcases le_total x z with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr h)) (le_max_right _ _)
  exact le_trans (mul_le_of_le_one_left (sub_nonneg.mpr h) hu) (le_max_left _ _)

theorem mix (a b u v t : ℝ) :
    t*(a-u)+(1-t)*(b-v) = (t*a+(1-t)*b)-(t*u+(1-t)*v) := by ring

theorem scaleDiff (x y z a b : ℝ) :
    (x-y)-(z-a)-b = (x-z)-(y-a)-b := by ring

theorem negative (t y z c b : ℝ) (ht : 0 < t)
    (hc : b+c < y-z) : t*(z-y+b) < -t*c := by nlinarith

theorem barrier (d f z a b c e : ℝ) (hc : 2*e < c)
    (h : d-f ≤ a-z-b-c+e) (hp : a-b-e ≤ d-(f-z)) :
    False := by linarith

theorem alternative (x y a b : ℝ) :
    min (x-a) (y-b) ≤ (x+y)/2-(a+b)/2 := by
  rcases le_total (x-a) (y-b) with h|h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]; linarith

#print axioms lowerMask
#print axioms mix
#print axioms scaleDiff
#print axioms negative
#print axioms barrier
#print axioms alternative

end BOC.HeightGodwit
