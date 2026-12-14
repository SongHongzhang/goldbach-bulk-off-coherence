import Mathlib

namespace BOC.OrbitCharge

theorem positive {a b l d t H : ℝ} (hH : 120 ≤ H) (ha : a ≤ H) (ha0 : 0 ≤ a)
    (hb : H/3 ≤ b) (hl : l ≤ 3*b/4+1/2) (ht : t ≤ 1/100)
    (hd : d ≤ 1/100) : b/6 ≤ (1-t)*b-l-d*a := by
  have : 0 ≤ b := by linarith
  nlinarith [mul_le_mul_of_nonneg_right ht this, mul_le_mul_of_nonneg_right hd ha0]

theorem paired {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let t := (x/b+y/a)/2
    2*(a*Real.sqrt t)*(b*Real.sqrt t) = a*x+b*y := by
  dsimp only
  have hs := Real.sq_sqrt (show 0 ≤ (x/b+y/a)/2 by positivity)
  calc
    _ = 2*a*b*Real.sqrt ((x/b+y/a)/2)^2 := by ring
    _ = _ := by rw [hs]; field_simp

theorem single (a l d : ℝ) :
    a*((-l-d*a)/2)+((-l-d*a)/2)*a = a*(-l-d*a) := by ring

theorem radical {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x-1)^2 ≤ (x-1)^2 := by
  have h : x-1 = (Real.sqrt x-1)*(Real.sqrt x+1) := by
    nlinarith [Real.sq_sqrt hx]
  rw [h, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _)
    (by nlinarith [Real.sqrt_nonneg x, sq_nonneg (Real.sqrt x)])

theorem variance {e d g v r : ℝ} (he : 0 < e)
    (h : v = r-2*(g/e)*g+(g/e)^2*e) :
    r+2*d*g+d^2*e = (d*e+g)^2/e + v := by
  rw [h]
  field_simp
  ring

theorem projection {e t z v y : ℝ} (he : 0 < e) (hy : |y| ≤ v)
    (ht : t = 2*z-y) (hs : 0 ≤ v-2*(t/(2*e))*z+(t/(2*e))^2*e) :
    t^2/(4*e) ≤ (1+|t|/(2*e))*v := by
  have h : -(t*y) ≤ |t| * v := (neg_le_abs _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  field_simp at hs ⊢
  rw [ht] at hs h ⊢
  nlinarith

theorem scalar {t e r : ℝ} (he : 0 < e) (hd : 0 ≤ e^2-r*t) :
    let c := t/(e+Real.sqrt (e^2-r*t))
    2*e*c-r*c^2 = t := by
  dsimp only
  have h := Real.sq_sqrt hd
  have hp : 0 < e+Real.sqrt (e^2-r*t) := by positivity
  field_simp
  rw [mul_comm r t] at h
  linear_combination -t*h

end BOC.OrbitCharge
#print axioms BOC.OrbitCharge.positive
#print axioms BOC.OrbitCharge.paired
#print axioms BOC.OrbitCharge.single
#print axioms BOC.OrbitCharge.radical
#print axioms BOC.OrbitCharge.variance
#print axioms BOC.OrbitCharge.projection
#print axioms BOC.OrbitCharge.scalar
