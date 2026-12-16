import Mathlib

namespace BOC.HeightDuo

theorem split (x y a : ℝ) :
    (x+y-a)^2 = x^2+y^2-a^2+2*(x-a)*(y-a) := by ring

theorem conditional {ι : Type*} [Fintype ι] (v : ι → ℝ) (h : ∑ i, v i = 0) :
    ∑ i, ∑ j, v i * v j = 0 := by
  simp_rw [← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]

theorem budget {ι : Type*} [Fintype ι] (F A B : ι → ℝ)
    (ha : ∑ i, F i * A i = ∑ i, A i ^ 2)
    (hb : ∑ i, F i * B i = ∑ i, B i ^ 2)
    (hab : ∑ i, A i * B i = 0) :
    ∑ i, A i ^ 2 + ∑ i, B i ^ 2 ≤ ∑ i, F i ^ 2 := by
  have h : 0 ≤ ∑ i, (F i ^ 2 + A i ^ 2 + B i ^ 2 -
      2*(F i*A i) - 2*(F i*B i) + 2*(A i*B i)) := by
    apply Finset.sum_nonneg
    intro i _
    nlinarith [sq_nonneg (F i - A i - B i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith

theorem common (x y a t r e : ℝ) (hx : t-e ≤ x) (hy : t-e ≤ y)
    (ha : a ≤ r*t+e) : (2-r)*t-3*e ≤ x+y-a := by linarith

theorem price (r c e : ℝ) :
    4*(c*((2-r)*c-3*e)-(2-r)*c^2/2) = 2*(2-r)*c^2-12*c*e := by ring

theorem single (c e : ℝ) : 4*(c*(c+e)-c^2/2) = 2*c^2+4*c*e := by ring

theorem shared (r c : ℝ) (hr : r ≤ 1/2) (hc : c^2 < 1) :
    3-2*(2-r)*c^2 < 2*(2-2*c^2) := by
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg c)]

theorem count (k p q e : ℝ) (h : q ≤ (1+e)*p^2) :
    k^4*q - (k^2*p)^2 ≤ e*(k^2*p)^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ k^4 by positivity)]

theorem step {G : Type*} [AddCommGroup G] (a r : G) (j d : ℕ) :
    a + (j+d) • r = (a+j • r) + d • r := by rw [add_smul, add_assoc]

theorem interval (length hits g : ℝ) (hl : 0 < length)
    (h : |g*hits-length| ≤ g) : |g*hits/length-1| ≤ g/length := by
  rw [show g*hits/length-1=(g*hits-length)/length by field_simp, abs_div,
    abs_of_pos hl]
  exact div_le_div_of_nonneg_right h hl.le

theorem two (x : ℝ) (h : 32*x^2 ≤ 4) : x < 3/8 := by nlinarith

#print axioms split
#print axioms conditional
#print axioms budget
#print axioms common
#print axioms price
#print axioms single
#print axioms shared
#print axioms count
#print axioms step
#print axioms interval
#print axioms two

end BOC.HeightDuo
