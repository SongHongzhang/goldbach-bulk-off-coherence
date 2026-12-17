import Mathlib

namespace BOC.HeightRhea

theorem sizes : (47:ℚ)/100 + 138/10000 + 513/1000 < 1 ∧
    (24:ℚ)/100 < 513/2000 ∧ (47:ℚ)/100 + 138/10000 < 49/100 := by norm_num

theorem dispersion (a b : ℝ) (ha : a ≤ 1/2) (hb : b ≤ 138/10000) :
    33/20*a+9/5*b-17/20 ≤ -16/100000 ∧ 15/8*(a+b)-1 ≤ -3/100 := by
  constructor <;> linarith

theorem derivative (t w : ℝ) (ht : 1 ≤ t) (hw : ((t-1)+1)/2 ≤ w) :
    1/2 ≤ w/t := by
  rw [le_div_iff₀ (by linarith : 0 < t)]
  linarith

theorem initial (t : ℝ) (ht : t ≤ 1) : (t+1)/2 ≤ 1 := by linarith

theorem enough : (101:ℚ)/100 < (1-130/138)*((4700/138+1)/2) := by norm_num

theorem harmonic (a b : ℝ) (ha : 1-130/138 ≤ a) (hb : (4700/138+1)/2 ≤ b) :
    101/100 < a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem order (x q u : ℕ)
    (hqu : x=q*u) (h : x < q*q) : u < q := by
  by_contra! h1
  have h2 := Nat.mul_le_mul_left q h1
  omega

theorem mask (a b c d : ℝ) (h : c=d) : a+b-c=a+b-d := by rw [h]

#print axioms sizes
#print axioms dispersion
#print axioms derivative
#print axioms initial
#print axioms enough
#print axioms harmonic
#print axioms order
#print axioms mask

end BOC.HeightRhea
