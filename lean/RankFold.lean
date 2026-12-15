import Mathlib

namespace BOC.RankFold
open Finset

theorem cost (m : ℕ) : m % 2 ≤ m ∧ m ≤ m % 2 + m*(m-1) := by
  refine ⟨Nat.mod_le _ _, ?_⟩
  by_cases h : m ≤ 1
  · have hv : m % 2 = m := Nat.mod_eq_of_lt (by omega)
    omega
  have h1 : m * 1 ≤ m * (m-1) := Nat.mul_le_mul_left m (by omega)
  omega

theorem stable {m n : ℕ} (h : m ≤ n) :
    n % 2 ≤ m % 2 + (n-m) ∧ m % 2 ≤ n % 2 + (n-m) := by omega

theorem total {ι : Type*} (s : Finset ι) (a b e : ι → ℕ)
    (h : ∀ j ∈ s, a j ≤ b j + e j ∧ b j ≤ a j + e j) :
    (∑ j ∈ s, b j % 2) ≤ (∑ j ∈ s, a j) + ∑ j ∈ s, e j ∧
    (∑ j ∈ s, a j) ≤ (∑ j ∈ s, b j % 2) + (∑ j ∈ s, e j) +
      ∑ j ∈ s, a j*(a j-1) := by
  constructor
  · rw [← sum_add_distrib]
    exact sum_le_sum fun j hj => le_trans (Nat.mod_le _ _) (h j hj).2
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have := h j hj
    have := (cost (a j)).2
    omega

theorem factor {p v u : ℝ} (hp : 4 < p) (hv : 4-u ≤ v) :
    1-v/p ≤ (1-1/p)^4 + u/p := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ p^3),
    sq_nonneg (2*p-1), sq_nonneg p]

theorem price (a b u : ℝ) :
    (u+(1-u)*a)+(u+(1-u)*(1-b))=1+u+(1-u)*(a-b) := by ring

theorem scale (m n q a b : ℝ) (hm : m ≠ 0) (hn : n ≠ 0) (h : 3*m+b ≠ 0) :
    (3*m*q/n)*(((3*m+a)/2)/((3*m+b)/2)-1)*(1+b/(3*m)) =
      q/n*(a-b) := by
  field_simp
  ring

theorem expansion {x : ℝ} (hx : -1/2 ≤ x) :
    0 ≤ x - Real.log (1+x) ∧ x - Real.log (1+x) ≤ 2*x^2 := by
  have hp : 0 < 1+x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  constructor
  · linarith [Real.log_le_sub_one_of_pos hp]
  · have hi : 1-(1+x)⁻¹ = x/(1+x) := by field_simp; ring
    have ha : x-2*x^2 ≤ x/(1+x) := by
      rw [le_div_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
    linarith

theorem power {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℕ) :
    Real.log (x^t / y^t) = t * Real.log (x/y) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hx.ne' hy.ne']
  ring

end BOC.RankFold
#print axioms BOC.RankFold.cost
#print axioms BOC.RankFold.stable
#print axioms BOC.RankFold.total
#print axioms BOC.RankFold.factor
#print axioms BOC.RankFold.price
#print axioms BOC.RankFold.scale
#print axioms BOC.RankFold.expansion
#print axioms BOC.RankFold.power
