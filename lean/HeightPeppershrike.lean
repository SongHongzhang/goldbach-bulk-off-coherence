import Mathlib

namespace BOC.HeightPeppershrike

theorem twoLayers (u x : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    |(1-u)*x| + |u*x| = |x| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr hv)]
  ring

theorem generalCost (u x : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    max (max |(1-u)*x| |u*x|) |(1-u)*x-u*x| = max (1-u) u * |x| := by
  have hm := abs_nonneg x
  rw [← sub_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr hv)]
  have he : |1-u-u| ≤ max (1-u) u := by
    rw [abs_le]
    constructor <;> linarith [le_max_left (1-u) u, le_max_right (1-u) u]
  rw [← max_mul_of_nonneg _ _ hm, max_eq_left (mul_le_mul_of_nonneg_right he hm)]

theorem stability (x y a b : ℝ) :
    |(x-y)-(a-b)| ≤ |x-a|+|y-b| := by
  rw [show x-y-(a-b)=(x-a)-(y-b) by ring]
  exact abs_sub _ _

theorem calibrated (u t w v x : ℝ) (h : w*(1-u+u*t)=v) :
    w*((1-u)*x+t*(u*x))=v*x := by rw [← h]; ring

theorem weighted (x y h : ℝ) (hh : 0 < h) :
    h*((1-y)*(x/h)+y*(x/h))=x := by field_simp; ring

theorem splitVariance (x y z : ℝ) :
    (1+x)*y+z=y+x*y+z := by ring

theorem half (u : ℝ) : 1/2 ≤ max (1-u) u := by
  linarith [le_max_left (1-u) u, le_max_right (1-u) u]

#print axioms twoLayers
#print axioms generalCost
#print axioms stability
#print axioms calibrated
#print axioms weighted
#print axioms splitVariance
#print axioms half

end BOC.HeightPeppershrike
