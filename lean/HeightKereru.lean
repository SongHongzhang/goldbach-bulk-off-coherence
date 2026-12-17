import Mathlib

namespace BOC.HeightKereru

theorem multiplicity (a b : ℕ) :
    (if 0 < a then 1 else 0 : ℕ) + (if 0 < b then 1 else 0 : ℕ) ≤
    (if 0 < a+b then 1 else 0 : ℕ) + (if 1 < a+b then 1 else 0 : ℕ) := by
  split_ifs <;> omega

theorem dichotomy (a b c d u : ℝ) (h : a+b ≤ c+d)
    (ha : 4*a ≥ 3*u) (hb : 4*b ≥ 3*u) : 3*c ≥ 4*u ∨ 6*d ≥ u := by
  by_contra! hg
  linarith

theorem small (a m u : ℝ) (hu : 0 ≤ u) (ha : 4*a < 3*u)
    (hm : 8*m ≥ 7*u) : (u/8)^4 ≤ (a-m)^4 := by
  rw [show (a-m)^4=(m-a)^4 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem bernoulli (p : ℝ) :
    p*(1-p)^2 + (1-p)*(-p)^2=p*(1-p) := by ring

theorem fourth (x y : ℝ) :
    (x+y)^4=x^4+4*x^3*y+6*x^2*y^2+4*x*y^3+y^4 := by ring

theorem gain (c k u : ℝ) (hc : 3*c ≥ 4*u) (hk : 6*k ≤ u) :
    6*(c-k) ≥ 7*u := by linarith

theorem tail (p : ℝ) (hp : 2 ≤ p) : 1/(p-1) ≤ 2/p := by
  apply (div_le_div_iff₀ (by linarith : 0 < p-1) (by linarith : 0 < p)).mpr
  linarith

#print axioms multiplicity
#print axioms dichotomy
#print axioms small
#print axioms bernoulli
#print axioms fourth
#print axioms gain
#print axioms tail

end BOC.HeightKereru
