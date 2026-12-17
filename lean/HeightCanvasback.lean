import Mathlib

namespace BOC.HeightCanvasback

def pay (k j : ℤ) := max 0 (k-j)

theorem laplace (k j : ℤ) :
    pay k (j-1) + pay k (j+1) - 2*pay k j = if j=k then 1 else 0 := by
  unfold pay
  split <;> omega

theorem peak (t a b c : ℝ) (hu : t ≤ 2/3) (ht : 0 ≤ t)
    (h : b ≤ a) (g : c ≤ b) :
    (1-t)*b+t/2*(a+c) ≤ (1-t)*a+t*b := by nlinarith

theorem tail (t a b c d : ℝ) (hu : t ≤ 1) (ht : 0 ≤ t)
    (h : b ≤ a) (g : c ≤ b) (f : d ≤ c) :
    (1-t)*c+t/2*(b+d) ≤ (1-t)*b+t/2*(a+c) := by nlinarith

theorem half (t : ℝ) (h : t ≤ 2/3) : t/2 ≤ 1-t := by linarith

theorem scale (r a u v : ℝ) :
    (r/a-u/a)*v=(r-u)*v/a := by ring

#print axioms laplace
#print axioms peak
#print axioms tail
#print axioms half
#print axioms scale

end BOC.HeightCanvasback
