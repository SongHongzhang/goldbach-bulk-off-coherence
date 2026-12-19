import Mathlib

namespace BOC.HeightRockPipit

variable {K : Type*} [Field K]

theorem rootProduct (x y u t v : K) (hx : x*u=v) (hy : y*t=v) :
    x*y*(u+t)=v*(x+y) := by
  linear_combination y*hx + x*hy

theorem samePair (x y u w a b c d v : K)
    (h₁ : x*a=v) (h₂ : y*b=v) (h₃ : u*c=v) (h₄ : w*d=v)
    (hs : x+y=u+w) (ht : a+b=c+d) (hn : a+b ≠ 0) :
    x=u ∨ x=w := by
  have he : x*y*(a+b)=u*w*(a+b) := by
    calc
      _ = v*(x+y) := by linear_combination y*h₁ + x*h₂
      _ = v*(u+w) := by rw [hs]
      _ = u*w*(c+d) := by linear_combination -w*h₃ - u*h₄
      _ = _ := by rw [ht]
  have hp := mul_right_cancel₀ hn he
  have : (x-u)*(x-w)=0 := by linear_combination x*hs - hp
  simpa only [mul_eq_zero, sub_eq_zero] using this

theorem orbit (x y t : K) (ht : t ≠ 0) : x*t*(y/t)=x*y := by field_simp

theorem orbitFree (r s a b : K) (hr : r ≠ 0 ∨ s ≠ 0)
    (h : r*a=r*b) (k : s/a=s/b) : a=b := by
  rcases hr with hr|hs
  · exact mul_left_cancel₀ hr h
  · simp only [div_eq_mul_inv] at k
    exact inv_injective (mul_left_cancel₀ hs k)

theorem energy (p e : ℝ) (h : e ≤ (p-1)^2+2*((p-1)^2-(p-1)))
    (hp : 1 ≤ p) : e ≤ 3*(p-1)^2 := by linarith

theorem fourth (p k : ℝ) (hp : 1 < p)
    (h : (p-1)*k^4 ≤ 3*p^2*(p-1)^2) : k^4 ≤ 3*p^3 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  nlinarith [show 0 ≤ p^2*(p-1) by have := sub_pos.mpr hp; positivity]

theorem localLoss (x : ℝ) (hx' : x ≤ 1) :
    (1-x)*(1-2*x) ≤ (1-x)^3 := by
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]

theorem primeLoss (p : ℝ) (hp : 2 < p) :
    (p-2)/(p-1) ≤ 1-1/p := by
  have : 0 < p-1 := by linarith
  have : 0 < p := by linarith
  field_simp
  linarith

theorem margin : (1:ℚ)/2 + 3/8 + 6/100 < 1 := by norm_num

#print axioms rootProduct
#print axioms samePair
#print axioms orbit
#print axioms orbitFree
#print axioms energy
#print axioms fourth
#print axioms localLoss
#print axioms primeLoss
#print axioms margin

end BOC.HeightRockPipit
