import Mathlib

namespace BOC.HeightKaka

theorem centered (x y p : ℝ) :
    (x-p)*(y-p) = x*y-p*x-p*y+p^2 := by ring

theorem averaged (f b c r t : ℝ) (hf : f ≤ b*r - t)
    (hr : 0 ≤ r) (hc : b ≤ c) : f ≤ c*r+|t| := by
  linarith [mul_le_mul_of_nonneg_right hc hr, neg_le_abs t]

theorem singleton (a b c d : ℝ) (ha : a = 0) : a*b*c*d = 0 := by simp [ha]

theorem excess (x t : ℝ) (ht : 0 < t) :
    max (|x|-t) 0 * t^3 ≤ x^4 := by
  rcases le_total |x| t with h|h
  · rw [max_eq_right (by linarith : |x|-t ≤ 0), zero_mul]
    positivity
  rw [max_eq_left (by linarith : 0 ≤ |x|-t)]
  calc
    _ ≤ |x| * t^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ |x| * |x|^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h _) (abs_nonneg _)
    _ = x^4 := by rw [← pow_succ', show (3:ℕ)+1=4 by rfl, Even.pow_abs (by norm_num : Even 4)]

theorem rank (d h n m : ℝ) (hh : 0 < h) (hn : 0 < n) (hm : 0 < m) :
    2*n*d/(3*h*m) * (3*h^2*m/(8*n)) = d*h/4 := by
  field_simp
  ring

theorem powers : (4:ℚ)/3-3*(2/3) = -2/3 ∧ (1:ℚ)/4+1/3 < 2/3 := by norm_num

#print axioms centered
#print axioms averaged
#print axioms singleton
#print axioms excess
#print axioms rank
#print axioms powers

end BOC.HeightKaka
