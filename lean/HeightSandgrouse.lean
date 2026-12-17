import Mathlib

namespace BOC.HeightSandgrouse

theorem enter (x y n r : ℤ) (hx : r < |2*x-n|) (hy : r < |2*y-n|)
    (hs : |x+y-n| ≤ r) :
    ((2*x < n ∧ n < 2*y) ∨ (2*y < n ∧ n < 2*x)) ∧
    |(|2*x-n| - |2*y-n|)| ≤ 2*r := by
  simp only [abs_le] at hs
  rw [lt_abs] at hx hy
  constructor
  · omega
  · rw [abs_le]
    simp only [abs_eq_max_neg]
    omega

theorem near (a b i j r : ℤ) (hr : 0 < r)
    (hai : 2*r*i ≤ a) (hau : a < 2*r*(i+1)) (hbj : 2*r*j ≤ b)
    (hbu : b < 2*r*(j+1)) (h : |a-b| ≤ 2*r) : |i-j| ≤ 1 := by
  rw [abs_le] at h ⊢
  rw [mul_add, mul_one] at hau hbu
  constructor <;> nlinarith

theorem conflict (a b : ℝ) (h : a=b) (ha : a=1) (hb : b= -1) : False := by linarith

theorem spare (m : ℝ) (hm : 1000 ≤ m) :
    2/(1+1.01) ≤ (m-2)/(m+2) := by
  rw [le_div_iff₀ (by linarith : 0 < m+2)]
  linarith

theorem thin (p t : ℝ) (hp : 0 < p) : p/2*(2*t/p)=t := by
  field_simp

theorem powers (h x r : ℝ) (hx : 0 ≤ x)
    (hr : r*h ≤ x) : x*r*h ≤ x^2 := by nlinarith [mul_le_mul_of_nonneg_left hr hx]

theorem budget (a b : ℝ) (h : 1/3 ≤ a-b) : 1/4 < a-b-1/2304 := by linarith

#print axioms enter
#print axioms near
#print axioms conflict
#print axioms spare
#print axioms thin
#print axioms powers
#print axioms budget

end BOC.HeightSandgrouse
