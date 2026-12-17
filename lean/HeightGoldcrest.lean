import Mathlib

namespace BOC.HeightGoldcrest

theorem variation (a b : ℝ) :
    max (b-a) 0 = b-min a b := by
  rcases le_total a b with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, sub_self]

theorem binary (a b : ℝ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    max (b-a) 0 = b-a*b := by
  rcases ha with h|h <;> rcases hb with k|k <;> rw [h,k] <;> norm_num

theorem stable (a b e : ℝ) (h : |a-b| ≤ e) : |max a 0-max b 0| ≤ e := by
  rw [abs_le] at h ⊢
  rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> constructor <;> linarith

theorem triangle (a b : ℝ) :
    max a 0 + max b 0 - max (a+b) 0 ≤ |b| := by
  rw [max_def a 0, max_def b 0, max_def (a+b) 0]
  split_ifs <;> linarith [le_abs_self b, neg_le_abs b]

theorem recombine (x y u v : ℝ) :
    (x-v)+(u-y)=x+u-(y+v) := by ring

theorem ratio (a h : ℝ) (hh : 0 < h) : (h*a)/h=a := by field_simp

theorem exponents (e : ℝ) (he : 0 < e) :
    1/3-e-1/3 < 0 ∧ 2/3-1 < (0:ℝ) := by constructor <;> linarith

#print axioms variation
#print axioms binary
#print axioms stable
#print axioms triangle
#print axioms recombine
#print axioms ratio
#print axioms exponents

end BOC.HeightGoldcrest
