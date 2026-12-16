import Mathlib

namespace BOC.HeightLongspur

open Finset

theorem flip (p q x y : ℝ) (hp : p=2*x) (hq : q=2*y) :
    (p-q)^2 + (p+q)^2 = 8*(x^2+y^2) := by rw [hp,hq]; ring

theorem midpoint (a b : ℝ) :
    a*b ≤ ((a+b)/2)^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem gap (a t : ℝ) (ha : 1 ≤ a) (ht : 0 ≤ t)
    (h : t^2 = a*(a+1)) : a+2/5 ≤ t ∧ t ≤ a+3/5 := by
  constructor
  · by_contra! g
    nlinarith [mul_pos (show 0 < a+2/5+t by linarith) (sub_pos.mpr g)]
  · by_contra! g
    nlinarith [mul_pos (show 0 < a+3/5+t by linarith) (sub_pos.mpr g)]

theorem defect (n r k e : ℝ) (hn : 0 < n) (he : e ≤ n/100)
    (hk : k ≤ 2*r) (hd : 4*(n-k)/25 ≤ e) : n/3 ≤ r := by linarith

theorem nuclear (r v : ℝ) (hr : 0 < r) (hv : 0 ≤ v)
    (h : r^2 ≤ v*(2*r+v)) : 2*r/5 ≤ v := by
  by_contra! g
  nlinarith [mul_pos hr (sub_pos.mpr g), mul_nonneg hv (sub_pos.mpr g).le]

theorem leverage (n a w : ℝ) (hn : 0 < n) (ha : 30 ≤ a)
    (h : 2*a*n/15 ≤ w+n) : a*n/10 ≤ w := by
  nlinarith [mul_le_mul_of_nonneg_right ha hn.le]

theorem sumEnergy (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ s, w i)^2 ≤ (s.card:ℝ)*∑ i ∈ s, (w i)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w)

theorem finitePopulation (m k t r : ℝ) (hm : 1 < m)
    (hk : 2*k ≤ m) (ht : 0 ≤ t) (hr : r ≤ k*t) :
    t/2 ≤ (m*t-r)/(m-1) := by
  rw [le_div_iff₀ (by linarith : 0 < m-1)]
  nlinarith [mul_le_mul_of_nonneg_right hk ht]

#print axioms flip
#print axioms midpoint
#print axioms gap
#print axioms defect
#print axioms nuclear
#print axioms leverage
#print axioms sumEnergy
#print axioms finitePopulation

end BOC.HeightLongspur
