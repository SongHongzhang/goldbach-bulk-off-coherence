import Mathlib

namespace BOC.HeightPrinia

theorem dispersion (a b : ℝ) (ha : a ≤ 1/2) (hb : b ≤ 6/1000) :
    33/20*a+9/5*b-17/20 ≤ -14/1000 ∧ 15/8*(a+b)-1 ≤ -5/100 := by
  constructor <;> linarith

theorem bv : (49:ℚ)/100 < (1-6/1000)/2 := by norm_num

theorem marginal (b : ℝ) (hb : 1 ≤ b) :
    0 < 1/(1+b) ∧ 2*(1/(1+b)) ≤ 1 := by
  have hp : 0 < 1+b := by linarith
  constructor
  · positivity
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith

theorem mean (b w : ℝ) (hb : 1 ≤ b) : 1/(1+b)*(w+b*w)=w := by
  have hp : 1+b ≠ 0 := by linarith
  field_simp

theorem pair (x y t : ℝ) (ht : 2*t ≤ 1) (h : y=1-x) :
    ¬ (x < t ∧ y < t) := by
  rintro ⟨h1,h2⟩
  linarith

theorem conserved (p g u r : ℝ) : (p+u-r)+(g-u+r)=p+g := by ring

theorem symmetry (a b p d g f h : ℝ)
    (he : g=a-2*b+p) (hc : b+f=d) :
    g+2*h=p+a-2*d+2*(f+h) := by linarith

theorem forced (a s y : ℝ) (ha : 1/3 ≤ a-s) (hy : 0 ≤ y) :
    1/4 ≤ a-s+y-1/2304 := by linarith

#print axioms dispersion
#print axioms bv
#print axioms marginal
#print axioms mean
#print axioms pair
#print axioms conserved
#print axioms symmetry
#print axioms forced

end BOC.HeightPrinia
