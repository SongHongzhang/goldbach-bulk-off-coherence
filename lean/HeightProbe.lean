import Mathlib

namespace BOC.HeightProbe
theorem skip (i j : ℕ) (h : i < j) :
    j^2+1+2*i ≤ j*(j+1)+i := by nlinarith

theorem after (i j : ℕ) (h : j < i) :
    j^2+1+j ≤ j*j+i := by nlinarith

theorem anchor (j : ℕ) (h : 0 < j) : j^2+1 ≤ j*(j+1) := by nlinarith

theorem smith (j b c : ℤ) :
    j^2+b-((j-1)^2+c) = 2*j-1+b-c := by ring

theorem adjacent (x : ℝ) (j : ℕ) :
    x^j+x^(j+2)-(x^(j+1)+x^(j+1)) = x^j*(1-x)^2 := by ring

theorem position (m i : ℝ) (hi : 1 ≤ i) (hu : i ≤ m) :
    m+1 ≤ (4*m+1-2*i)-i ∧ 4*m+1-2*i ≤ 4*m-1 := by
  constructor <;> linarith

theorem decrease (x y : ℝ) (h : y ≤ 3/8) (hx : 0 ≤ x) :
    2*x*(-1+2*y) ≤ -x/2 := by nlinarith

theorem increase (x y : ℝ) (h : 9/10 ≤ y) (hx : 0 ≤ x) :
    x ≤ 2*x*(-1+2*y) := by nlinarith

theorem shares (m a b c d : ℝ) (hm : 0 < m)
    (h : a + c ≤ b) (hg : 0 ≤ c) (hd : 0 < d) (hu : d ≤ 4*m) :
    c/(4*m) ≤ (b-a)/d := by
  rw [div_le_div_iff₀ (by positivity) hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) hg,
    mul_nonneg (sub_nonneg.mpr h) hm.le]

theorem wrap (M P a t : ℤ) (hm : 0 < M) (hp : 8*M < P)
    (ha : |a| ≤ 3*M) (ht : |t| ≤ 3*M) (he : P ∣ t-a) : t=a := by
  by_contra hh
  have hn : t-a ≠ 0 := sub_ne_zero.mpr hh
  have hd : P ∣ |t-a| := by
    rcases le_total 0 (t-a) with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, dvd_neg]
  have hf : P ≤ |t-a| := Int.le_of_dvd (abs_pos.mpr hn) hd
  linarith [abs_sub t a]

#print axioms skip
#print axioms after
#print axioms anchor
#print axioms smith
#print axioms adjacent
#print axioms position
#print axioms decrease
#print axioms increase
#print axioms shares
#print axioms wrap

end BOC.HeightProbe
