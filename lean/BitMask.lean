import Mathlib

namespace BOC.BitMask

open Complex

theorem endpoints {a M n T : ℝ} (h : 2*a+n = T*M) (u : ℝ) :
    a-(T-1-u)*M = M-(a+n-u*M) ∧
    a+n-(T-1-u)*M = M-(a-u*M) := by
  constructor <;> linear_combination h

theorem phase {a M n T : ℝ} (h : 2*a+n = T*M)
    (u c δ ξ : ℝ) :
    c*(a-u*M) + c*(a-(T-1-u)*M) + (ξ-c*M) - δ*ξ =
      ξ-c*(n+δ*M)-δ*(ξ-c*M) := by
  linear_combination c*h

theorem conjugate (x y : ℂ) :
    4 * (x*y).re = ‖x + star y‖^2 - ‖x - star y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem complementary {ι : Type*} (s : Finset ι) (e w f : ι → ℝ) :
    (∑ i ∈ s, w i*f i) - (∑ i ∈ s, e i*(w i*f i)) =
      ∑ i ∈ s, (1-e i)*w i*f i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem indicator {x : ℝ} (h : x = 0 ∨ x = 1) : (1-x)^2 = 1-x := by
  rcases h with rfl|rfl <;> norm_num

theorem replace (x y u v : ℂ) :
    (x+u)*(y+v)-x*y = x*v+u*y+u*v := by ring

theorem variance {ι : Type*} (s : Finset ι) (p w : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ p i) (h' : ∀ i ∈ s, p i ≤ 1) :
    (∑ i ∈ s, (p i*(1-p i)) * w i^2) ≤ (∑ i ∈ s, w i^2) / 4 := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hp := mul_le_mul_of_nonneg_left (h' i hi) (h i hi)
  nlinarith [sq_nonneg ((p i-1/2)*w i)]

#print axioms endpoints
#print axioms phase
#print axioms conjugate
#print axioms complementary
#print axioms indicator
#print axioms replace
#print axioms variance
end BOC.BitMask
