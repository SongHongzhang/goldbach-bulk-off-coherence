import Mathlib

namespace BOC.AxisGauss

theorem twoBases (a b : ℝ) : 0 ≤ max a b - (a+b)/2 := by
  linarith [le_max_left a b, le_max_right a b]

theorem bias {ε M t : ℝ} (h : 0 ≤ ε) (ht : ε*t^2/2 ≤ M) :
    (ε*t)^2 ≤ 2*ε*M := by
  nlinarith [mul_le_mul_of_nonneg_left ht h]

theorem endpoints (p : ℝ) : 4*p*(1-p) = 1-4*(p-1/2)^2 := by ring

theorem boundary {w b p : ℝ} (hw : 0 < w) (h : 2*p*(1-p) ≤ b/(2*w)) :
    w*(1-4*(p-1/2)^2) ≤ b := by
  rw [← endpoints]
  rw [le_div_iff₀ (by positivity)] at h
  linarith

theorem normal {a b u v : ℝ} (h : 0 < u) (he : (a-b)^2 = u^2) :
    v*((a*(a-b)+b*(b-a))/u) = v*u := by
  have ht : a*(a-b)+b*(b-a) = u^2 := by linarith
  rw [ht, sq, mul_div_cancel_right₀ _ h.ne']

theorem aggregate {α : Type*} [Fintype α] {x y : α → ℝ} {d : ℝ}
    (h : ∀ i, d * x i ≤ y i) : d * ∑ i, x i ≤ ∑ i, y i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

theorem rangeBound {x z a c : ℝ} (h : a ≤ x) (h' : x ≤ a+c) :
    z*x ≤ z*a + max z 0*c := by
  rcases le_total z 0 with hz|hz
  · rw [max_eq_right hz]
    nlinarith
  · rw [max_eq_left hz]
    nlinarith

theorem finish {l w r s : ℝ} (hw : 0 < w) (h : s*(2*l*w) ≤ 2*w*r) :
    s*l ≤ r := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*w by positivity)
  linarith

#print axioms twoBases
#print axioms bias
#print axioms endpoints
#print axioms boundary
#print axioms normal
#print axioms aggregate
#print axioms rangeBound
#print axioms finish

end BOC.AxisGauss
