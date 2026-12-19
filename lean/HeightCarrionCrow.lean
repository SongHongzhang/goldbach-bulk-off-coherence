import Mathlib

namespace BOC.HeightCarrionCrow

theorem density (a : ℝ) : (1+a)^2-1=2*a+a^2 := by ring

theorem additive (a r g d : ℝ) (h : d=a+g) :
    d-(g-r)=a+r := by linarith

theorem minor (x y t e : ℝ) (hx : |x| ≤ e) (hy : |y| ≤ e) (ht : t ≤ 1)
    (ht' : -1 ≤ t) : |x-t*y| ≤ 2*e := by
  have h : |t*y| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg y) (abs_le.mpr ⟨ht',ht⟩)).trans hy
  exact (abs_sub _ _).trans (by linarith)

theorem mixed (p s : ℂ) :
    (p+s)^2-p^2=2*p*s+s^2 := by ring

theorem balance (K M D r t : ℝ)
    (h₀ : |M-D| ≤ 1/8) (h₁ : |r-K| ≤ 1/8)
    (h₂ : |t| ≤ 1/8) (hK : 1 ≤ K) :
    M-(D-r+t)>1/1152 := by
  linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).1,(abs_le.mp h₂).2]

theorem lambdaBound (a b : ℝ) (ha : 1/2 ≤ a) (hb : 1 ≤ b) :
    1 ≤ ((1+a)^2-1)*b := by
  have h : 1 ≤ (1+a)^2-1 := by nlinarith
  nlinarith

theorem tailKernel (x : ℝ) (hx : 0 ≤ x) :
    min 1 (x*x) ≤ x := by
  rcases le_total 1 x with h|h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by nlinarith)

theorem averaging {ι : Type*} (s : Finset ι) (f : ι → ℝ) (m : ℝ)
    (h : ∀ i ∈ s, m ≤ f i) : (s.card : ℝ)*m ≤ ∑ i ∈ s, f i := by
  simpa using Finset.sum_le_sum h

theorem partWeight (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (s+t)/(s*t)=1/s+1/t := by field_simp; ring

#print axioms density
#print axioms additive
#print axioms minor
#print axioms mixed
#print axioms balance
#print axioms lambdaBound
#print axioms tailKernel
#print axioms averaging
#print axioms partWeight

end BOC.HeightCarrionCrow
