import Mathlib

namespace BOC.HeightLeafbird

theorem shift (x y u v e : ℝ) (a : u ≤ x-y) (b : x-y ≤ v)
    (c : 0 ≤ y) (d : y ≤ e) : u ≤ x ∧ x ≤ v+e := by
  constructor <;> linarith

theorem ratio (x y h k a b : ℝ) (g : a*h ≤ x) (j : x ≤ b*h)
    (u : h-k ≤ y) (v : y ≤ h+k) :
    (1-b)*h-k ≤ y-x ∧ y-x ≤ (1-a)*h+k := by
  constructor <;> linarith

theorem upperTail (m d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hm : m ≤ (1+e/4)*d) (h : e < 1) :
    (1-e)*m+e*d/4 < d := by
  nlinarith [mul_pos he hd, mul_pos (sq_pos_of_pos he) hd]

theorem lowerTail (m d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hm : (2-e/4)*d ≤ m) (h : e < 1) :
    d < (1/2+e)*m-e*d/4 := by
  nlinarith [mul_pos he hd, mul_pos he (show 0 < (1-e)*d by nlinarith [mul_pos (sub_pos.mpr h) hd])]

theorem loss (w u d m r : ℝ) (h : w ≤ (1-u)*m+u*r)
    (g : r ≤ d/4) (a : 0 ≤ u) :
    w ≤ (1-u)*m+u*d/4 := by nlinarith

#print axioms shift
#print axioms ratio
#print axioms upperTail
#print axioms lowerTail
#print axioms loss

end BOC.HeightLeafbird
