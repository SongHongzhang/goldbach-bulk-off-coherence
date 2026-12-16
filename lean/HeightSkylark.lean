import Mathlib

namespace BOC.HeightSkylark

open Finset

theorem nearAngle (K M Q : ℝ) (hm : M ≠ 0) (hq : Q ≠ 0) (h : Q=M*K+1) :
    1/M-K/Q=1/(M*Q) := by
  field_simp
  linarith

theorem rootBudget (N M : ℝ) (h : 0 < M) (b : M ≤ 2*N) :
    1/N ≤ 2/M := by
  have : 0 < N := by linarith
  exact (div_le_div_iff₀ this h).mpr (by linarith)

theorem leakage (p a : ℝ) (h : 1-a^2/2 ≤ p) : 1-p^2 ≤ a^2 := by
  nlinarith [sq_nonneg (1-p)]

theorem plusCell (a b t v w : ℂ) :
    a*t-b*t-(a*v-b*v)*w = (a-b)*(t-w*v) := by ring

theorem minusCell (a b t v w : ℂ) :
    b*t-a*t-(b*v-a*v)*w = -(a-b)*(t-w*v) := by ring

theorem oppositeBase (a b : ℂ) (N z : ℕ) (h : z ≤ N) :
    (a^(N-z)*b^(N+1+z))*(a^(N+1+z)*b^(N-z))=(a*b)^(2*N+1) := by
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, mul_pow]
  rw [show N-z+(N+1+z)=2*N+1 by omega,show N+1+z+(N-z)=2*N+1 by omega]

theorem rowError {ι : Type*} [Fintype ι] [DecidableEq ι] (p f : ι → ℝ) (j : ι) (B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ B) :
    |(∑ i, p i * f i) - f j| ≤ B * (1-p j) := by
  have key : ∑ i ∈ univ.erase j, p i = 1-p j := by
    rw [sum_erase_eq_sub (mem_univ j), hs]
  have lo : 0 ≤ ∑ i ∈ univ.erase j, p i * f i :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (hf i).1
  have hi : ∑ i ∈ univ.erase j, p i * f i ≤ (1-p j)*B := by
    rw [← key, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hp i)
  have hn : 0 ≤ 1-p j := by rw [← key]; exact sum_nonneg fun i _ => hp i
  rw [sum_erase_eq_sub (mem_univ j)] at lo hi
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (hf j).2 hn]
  · nlinarith [mul_nonneg hn (hf j).1]

#print axioms nearAngle
#print axioms rootBudget
#print axioms leakage
#print axioms plusCell
#print axioms minusCell
#print axioms oppositeBase
#print axioms rowError

end BOC.HeightSkylark
