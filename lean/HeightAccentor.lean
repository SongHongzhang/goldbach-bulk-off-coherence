import Mathlib

namespace BOC.HeightAccentor

theorem support (x a : ℝ) (hx : 0 < x) (ha : 0 ≤ a) (h : x*a = 0) :
    a = 0 := by nlinarith

theorem force (r s t : ℝ) (h : (r+s)/2=t) : s=2*t-r := by linarith

theorem same (r s a b : ℝ) (ha : r+s=a) (hb : r+b=a) :
    s=b := by linarith

theorem ratioOrder (x y u v c : ℝ) (h : x+v ≥ c)
    (hx : x+y=c) (hu : u+v=c) : u-v ≤ x-y := by linarith

theorem cost (x y t l : ℝ) :
    t*((1-t)*x-l)+(1-t)*(-t*y-l)=t*(1-t)*(x-y)-l := by ring

theorem dual (x y t l : ℝ) (ht : 0 < t) (hs : t < 1) (h : y ≤ x) :
    -l ≤ t*((1-t)*x-l)+(1-t)*(-t*y-l) := by
  rw [cost]
  linarith [mul_nonneg (mul_nonneg ht.le (sub_pos.mpr hs).le) (sub_nonneg.mpr h)]

theorem marginals (a b w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*(w/a)=w ∧ b*(w/b)=w := by
  constructor <;> field_simp

theorem alternate (a b c : ℝ) :
    (a-c)+(b+c)=a+b := by ring

theorem cycleBound (a b c : ℝ) (h : c ≤ min a b) :
    0 ≤ a-c ∧ 0 ≤ b-c :=
  ⟨sub_nonneg.mpr (le_trans h (min_le_left _ _)),
    sub_nonneg.mpr (le_trans h (min_le_right _ _))⟩

theorem loss (e a : ℝ) (he : e=0 ∨ e=1) (ha : 0 ≤ a) (hb : a ≤ 1) :
    |e-a| = e+a-2*e*a := by
  rcases he with h|h
  · rw [h, abs_of_nonpos (by linarith : 0-a ≤ 0)]
    ring
  · rw [h, abs_of_nonneg (by linarith : 0 ≤ 1-a)]
    ring

theorem edgeBound (p q x : ℝ) (hp : x < p*q) (hx : 0 < x) :
    x/(p*q) < 1 := (div_lt_one (by linarith : 0 < p*q)).mpr hp

#print axioms support
#print axioms force
#print axioms same
#print axioms ratioOrder
#print axioms cost
#print axioms dual
#print axioms marginals
#print axioms alternate
#print axioms cycleBound
#print axioms loss
#print axioms edgeBound
end BOC.HeightAccentor
