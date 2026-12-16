import Mathlib

namespace BOC.HeightSawbill

theorem rotation (x y : ℤ) : x*x-(-y)*y=x^2+y^2 := by ring

theorem gaussian (x y t : ℤ) :
    (x*t-y)^2+(x+y*t)^2 = (x^2+y^2)*(t^2+1) := by ring

theorem scaleFive (x y : ℤ) :
    (3*x-4*y)^2+(4*x+3*y)^2=25*(x^2+y^2) := by ring

theorem saving (a : ℝ) : a^2+(a+1)^2-2*a*(a+1) = 1 := by ring

theorem centered (n m a : ℝ) :
    (n-m)*a^2+m*(a+1)^2 =
    n*a*(a+1)+n/2+(2*a+1)*(m-n/2) := by ring

theorem paired (p q x y : ℝ) :
    (p+q)/2-(min (p-x) (q-y)+min x y) =
    (|p-q-(x-y)|+|x-y|)/2 := by
  simp only [min_def, abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem interpolation (l a z : ℝ) (h : 2*a ≤ l) (g : l ≤ 2*(a+1)) :
    (2*a+1)*z-|z| ≤ l*z := by
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    nlinarith [mul_le_mul_of_nonneg_right h hz]
  · rw [abs_of_nonpos hz]
    nlinarith [mul_le_mul_of_nonpos_right g hz]

theorem readout (p n d a : ℝ) :
    (n*a*(a+1)+(2*a+1)*(p-n/2)) -
    (n*a*(a+1)+(2*a+1)*(p-d-n/2)) = (2*a+1)*d := by ring

#print axioms rotation
#print axioms gaussian
#print axioms scaleFive
#print axioms saving
#print axioms centered
#print axioms paired
#print axioms interpolation
#print axioms readout

end BOC.HeightSawbill
