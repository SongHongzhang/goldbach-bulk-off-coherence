import Mathlib

namespace BOC.BitMoment

theorem squares {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ℝ)
    (lo : ∀ i ∈ s, 0 ≤ a i) (hi : ∀ i ∈ s, a i ≤ b) :
    (∑ i ∈ s, (a i)^2) ≤ b * ∑ i ∈ s, a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi' => by
    simpa [sq] using mul_le_mul_of_nonneg_right (hi i hi') (lo i hi')

theorem both {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, (a i + b i)^2) ≤
      2 * ((∑ i ∈ s, (a i)^2) + ∑ i ∈ s, (b i)^2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by linarith [sq_nonneg (a i - b i)]

theorem window {M T n a r u k p q δ : ℤ} (h : 2*a+n=M*T)
    (hp : p=r+u*M-a) (hq : q=M-r+δ+(T-1-k)*M-a) :
    p+q=n+δ+(u-k)*M := by
  linear_combination hp + hq - h

theorem localWeight (x : ℝ) (hx : 3 ≤ x) :
    (1+1/(x-1))^2 ≤ 1+4/x := by
  have hp : 0 < x-1 := by linarith
  have hq : 0 < x := by linarith
  field_simp
  nlinarith [sq_nonneg (x-3)]

theorem bad {ι : Type*} (s : Finset ι) (a : ι → ℝ) (μ e : ℝ) (he : 0 < e)
    (h : e ≤ μ) :
    e^2 * (∑ i ∈ s, if a i < 0 then (1:ℝ) else 0) ≤
    ∑ i ∈ s, (a i-μ)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hc
  · rw [mul_one]
    nlinarith [show e ≤ μ - a i by linarith]
  · rw [mul_zero]
    exact sq_nonneg _

theorem batch {C L e : ℝ} (h : 60*C < L*e^2) (hl : 0 < L)
    (he : 0 < e) : C/L/e^2 < 1/60 := by
  rw [div_lt_iff₀ (by positivity : 0 < e^2), div_lt_iff₀ hl]
  linarith

#print axioms squares
#print axioms both
#print axioms window
#print axioms localWeight
#print axioms bad
#print axioms batch
end BOC.BitMoment
