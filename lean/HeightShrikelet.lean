import Mathlib

namespace BOC.HeightShrikelet

theorem centered (a b m : ℝ) :
    (b/2-b*m)-(a/2-a*m)=(m-1/2)*(a-b) := by ring

theorem outer (a b m e : ℝ) :
    e-(m-1/2)*(a-b)=(m-1/2)*(b-a)+e := by ring

theorem twoParts (x y : ℝ) :
    |x| - |x+y| ≤ |y| := by
  have h := abs_sub (x+y) y
  rw [add_sub_cancel_right] at h
  linarith

theorem lower (x y c : ℝ) (h : |x|+|y| ≤ 2*c) :
    |x|-|x+y|/2 ≤ c := by linarith [twoParts x y]

theorem shiftThree (c a b : ℝ) (ha : 2*c ≤ a) (hb : 4*c ≤ b) :
    c ≤ (a+b)/2-2*c := by linarith

theorem factor (h v d : ℝ) (hh : 0 < h) (hv : 0 < v) :
    v*(d/(h*v^2))=d/(h*v) := by field_simp

theorem normalized (h v m : ℝ) (hh : 0 < h) (hv : 0 < v) :
    (m-1/2)/(h*v)=m/(h*v)-1/(2*h*v) := by field_simp

#print axioms centered
#print axioms outer
#print axioms twoParts
#print axioms lower
#print axioms shiftThree
#print axioms factor
#print axioms normalized

end BOC.HeightShrikelet
