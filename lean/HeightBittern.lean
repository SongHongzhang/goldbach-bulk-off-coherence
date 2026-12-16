import Mathlib

namespace BOC.HeightBittern

theorem leakage (p q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (h : p=2*q-q^2) :
    0 ≤ p-q ∧ (p-q)^2 ≤ p-p^2 := by
  rw [h]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hu))
      (sq_nonneg (1-q))]

theorem chooseScale (s : ℝ) (h : 0 ≤ s) (hu : s ≤ 1) :
    s ≤ 4*s/(1+s)^2 ∧ 4*s/(1+s)^2 ≤ 1 := by
  have hp : 0 < (1+s)^2 := by positivity
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg h (sub_nonneg.mpr hu),
      mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hu)]
  · rw [div_le_iff₀ hp]; nlinarith [sq_nonneg (1-s)]

theorem matchScale (s c l : ℝ) (hc : c=(1+s)/2) (hl : l*c^2=s) :
    2*c-l*c^2=1 := by rw [hl,hc]; ring

theorem dilate (p t l : ℝ) (h : t^2=p*(l-p)) :
    p*p+t*t=l*p ∧ p*t+t*(l-p)=l*t ∧ t*t+(l-p)^2=l*(l-p) := by
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem complement (p t l c : ℝ) (h : t^2=p*(l-p)) (hc : 2*c-l*c^2=1) :
    (1-c*p)^2+(c*t)^2=1-p := by
  rw [mul_pow, h]
  linear_combination -p*hc

theorem transfer (s c l p : ℝ) (hl : l*c^2=s) :
    c^2*(p*(l-p))=s*p-c^2*p^2 := by rw [← hl]; ring

theorem accounting (a m s v : ℝ) (h : v=(1+s)/2) :
    a-2*v*m+s*m=a-m := by rw [h]; ring

theorem floorCost (x y m b : ℝ) (hx : |x-y| ≤ b) (hm : |m| ≤ b) :
    |x*m-y*m| ≤ b^2 := by
  rw [← sub_mul, abs_mul, sq]
  exact mul_le_mul hx hm (abs_nonneg _) ((abs_nonneg _).trans hx)

#print axioms leakage
#print axioms chooseScale
#print axioms matchScale
#print axioms dilate
#print axioms complement
#print axioms transfer
#print axioms accounting
#print axioms floorCost

end BOC.HeightBittern
