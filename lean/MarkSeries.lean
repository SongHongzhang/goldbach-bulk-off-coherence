import Mathlib

open Finset

namespace BOC.MarkSeries

/-- Exponential coefficients after summing over the number of unmarked coordinates. -/
noncomputable def coeff (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => ((k : ℂ) - z) / (k+1) * coeff z k

/-- The recurrence from differentiating the simplex integral has at most one solution. -/
theorem unique (z : ℂ) (c : ℕ → ℂ) (h0 : c 0 = 1)
    (h : ∀ k : ℕ, (k+1 : ℂ) * c (k+1) = -z * ∑ i ∈ range (k+1), c i) :
    c = coeff z := by
  funext k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have prev : (k : ℂ) * c k = -z * ∑ i ∈ range k, c i := by
      cases k with
      | zero => simp
      | succ l => simpa using h l
    have next := h k
    rw [sum_range_succ, mul_add, ← prev] at next
    rw [coeff, ← ih, div_mul_eq_mul_div]
    apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k : (k : ℂ) + 1 ≠ 0)).mpr
    rw [mul_comm, next]
    ring

theorem pochhammer (z : ℂ) (k : ℕ) :
    coeff z k * (k.factorial : ℂ) = ∏ i ∈ range k, ((i : ℂ) - z) := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, prod_range_succ, ← ih]
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp

theorem negativeOne (k : ℕ) : coeff (-1) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [coeff, ih, sub_neg_eq_add, div_self (by exact_mod_cast Nat.succ_ne_zero k), mul_one]

theorem first : coeff 1 1 = -1 := by norm_num [coeff]

theorem positiveOne (k : ℕ) : coeff 1 (k+2) = 0 := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih => rw [coeff, ih, mul_zero]

/-- All nonnegative integer arguments truncate the exponential series. -/
theorem truncate (n j : ℕ) : coeff n (n+1+j) = 0 := by
  induction j with
  | zero => rw [Nat.add_zero, coeff, sub_self, zero_div, zero_mul]
  | succ j ih => rw [Nat.add_succ, coeff, ih, mul_zero]

theorem parity (n m : ℕ) :
    (-1 : ℂ)^(n+1) * (-1 : ℂ)^(m+1) = (-1 : ℂ)^n * (-1 : ℂ)^m := by
  rw [pow_succ, pow_succ]
  ring

end BOC.MarkSeries

#print axioms BOC.MarkSeries.unique
#print axioms BOC.MarkSeries.pochhammer
#print axioms BOC.MarkSeries.negativeOne
#print axioms BOC.MarkSeries.first
#print axioms BOC.MarkSeries.positiveOne
#print axioms BOC.MarkSeries.truncate
#print axioms BOC.MarkSeries.parity
