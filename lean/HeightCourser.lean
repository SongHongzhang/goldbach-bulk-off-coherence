import Mathlib

namespace BOC.HeightCourser

theorem encode (P R V h : ℝ) (a : 0 < h) :
    h * (P/h + (1-R)/(h*V)) = P-R/V+1/V := by
  by_cases b : V = 0
  · simp [b]
    field_simp
  field_simp
  ring

theorem range01 (P r b : ℝ) (hp : 0 ≤ P) (hu : P ≤ 1)
    (hr : 0 ≤ r) (ht : r ≤ 1) (hb : b=0 ∨ b=1) (hs : P*b=P) :
    0 ≤ P+r*(1-b) ∧ P+r*(1-b) ≤ 1 := by
  rcases hb with rfl | rfl <;> constructor <;> nlinarith

theorem center (x y z w : ℝ) :
    (x+z)-(y+z)-w = x-y-w := by ring

theorem direction (q a h k n : ℝ) (hh : 0 < h) (hk : 0 < k) :
    (5*h*k/(2*n))*(2/(5*h*k)*a*q)=a*q/n := by
  by_cases hn : n=0
  · simp [hn]
  field_simp

theorem countBad {ι : Type*} (s : Finset ι) (f : ι → ℝ) (e : ℝ)
    (he : 0 ≤ e) (h : ∀ x ∈ s, e ≤ f x) :
    (s.card:ℝ)*e^2 ≤ ∑ i ∈ s, f i^2 := by
  simpa using Finset.sum_le_sum (s := s)
    (fun i hi => pow_le_pow_left₀ he (h i hi) 2)

#print axioms encode
#print axioms range01
#print axioms center
#print axioms direction
#print axioms countBad

end BOC.HeightCourser
