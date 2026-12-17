import Mathlib

namespace BOC.HeightGreenfinch

theorem polar (a b : ℝ) :
    1-a*b = (1-a)+(1-b)-(1-a)*(1-b) := by ring

theorem intersect (p i j : ℝ) :
    (1-(1-p)*i)*(1-(1-p)*j) - (1-(1-p)*i) - (1-(1-p)*j) + 1 =
      (1-p)^2*(i*j) := by ring

theorem code (h f g : ℝ) (hh : 0 < h) :
    (2*h)^2*((1-f/(2*h))*(1-g/(2*h))-1+(f+g)/(2*h))=f*g := by
  field_simp
  ring

theorem perturb (a b x y e : ℝ) (ha : |a| ≤ 1) (hy : |y| ≤ 1)
    (hx : |x-a| ≤ e) (hb : |y-b| ≤ e) : |x*y-a*b| ≤ 2*e := by
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have he : 0 ≤ e := le_trans (abs_nonneg _) hx
  linarith [mul_le_mul hx hy (abs_nonneg y) he, mul_le_mul ha hb (abs_nonneg _) zero_le_one]

theorem summed {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (e : ℝ)
    (h : ∀ i ∈ s, |a i - b i| ≤ e) :
    |∑ i ∈ s, a i - ∑ i ∈ s, b i| ≤ s.card * e := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum h

theorem budget (a b x y e : ℝ) (ha : |a-x| ≤ e) (hb : |b-y| ≤ e) :
    |a+2*b-(x+2*y)| ≤ 3*e := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem permuted (a b n d : ℕ) (h : a+b ≤ n) (ha : d ≤ a) (hb : d ≤ b) :
    a-d ≤ n-b ∧ b-d ≤ n-a := by omega

#print axioms polar
#print axioms intersect
#print axioms code
#print axioms perturb
#print axioms summed
#print axioms budget
#print axioms permuted

end BOC.HeightGreenfinch
