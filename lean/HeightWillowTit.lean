import Mathlib

namespace BOC.HeightWillowTit

theorem incidence (p q k : ℝ) (hk : 1 ≤ k) (hq : 0 < q) (hh : 0 ≤ p) :
    1 - (k-1)*p/q ≤ 1 := by
  exact sub_le_self _ (div_nonneg (mul_nonneg (by linarith) hh) hq.le)

theorem includeRatio (n k j : ℝ) (h : 0 < n) (hj : 0 ≤ j) (hk : 2*j ≤ k)
    (g : k ≤ n) : k/(2*n) ≤ (k-j)/(n-j) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem cost (b a e : ℝ) (hb : b < 1) :
    (a/(1-b)+e)*(1-b)=a+e*(1-b) := by
  have hn : 1-b ≠ 0 := by linarith
  field_simp

theorem transfer (c t e : ℝ) (hc : 0 ≤ c) (he : |e| ≤ t) :
    |c*e| ≤ c*t := by
  rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left he hc

theorem opposite (p q r : ℤ) : (p+r)-(q-r) - (p-q)=2*r := by ring

#print axioms incidence
#print axioms includeRatio
#print axioms cost
#print axioms transfer
#print axioms opposite

end BOC.HeightWillowTit
