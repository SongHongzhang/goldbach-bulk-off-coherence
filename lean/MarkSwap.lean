import Mathlib

namespace BOC.MarkSwap
open Finset

theorem product {ι : Type*} (s : Finset ι) (v f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, v i*v j*(f i*g j)) =
    (∑ i ∈ s, v i*f i)*(∑ j ∈ s, v j*g j) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem rows {ι : Type*} (s : Finset ι) (v : ι → ℤ) (h : ∑ j ∈ s, v j = 0)
    (a : ι → ι → ℤ) (i : ι) (k : ℤ) :
    (∑ j ∈ s, (a i j - 2*k*v i*v j)) = ∑ j ∈ s, a i j := by
  rw [sum_sub_distrib, ← mul_sum, h, mul_zero, sub_zero]

theorem capacity {a k i j : ℤ} (h : 2*k*|i| * |j| ≤ a) (hk : 0 ≤ k) :
    0 ≤ a-2*k*i*j := by
  apply sub_nonneg.mpr
  refine le_trans (le_abs_self _) ?_
  simpa only [abs_mul, abs_of_nonneg hk, abs_of_nonneg (by decide : (0:ℤ) ≤ 2)] using h

theorem loops {a : ℤ} (h : Even a) (k v : ℤ) : Even (a-2*k*v*v) := by
  rcases h with ⟨t, ht⟩
  exact ⟨t-k*v*v, by rw [ht]; ring⟩

theorem corner (m : ℕ) (k : ℝ) :
    (1-0:ℝ)^m*(1-k*0) = 1 := by simp

theorem root (m : ℕ) {k : ℝ} (hk : k ≠ 0) :
    (1-k⁻¹)^m*(1-k*k⁻¹) = 0 := by simp [hk]

theorem bound {x k : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) (m : ℕ) (hx' : x ≤ 1) :
    |(1-x)^m*(1-k*x)| ≤ Real.exp (-x*m)*(1+k*x) := by
  rw [abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hx'), mul_comm (-x), Real.exp_nat_mul]
  apply mul_le_mul
  · exact pow_le_pow_left₀ (sub_nonneg.mpr hx') (by linarith [Real.add_one_le_exp (-x)]) _
  · exact (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg (mul_nonneg hk hx)])
  · exact abs_nonneg _
  · positivity

theorem sign {x y e : ℝ} (hx : |x| ≤ e) (hy : 1/1152 + e < y) :
    x-y < -(1/1152) := by linarith [(abs_le.mp hx).2]

end BOC.MarkSwap
#print axioms BOC.MarkSwap.product
#print axioms BOC.MarkSwap.rows
#print axioms BOC.MarkSwap.capacity
#print axioms BOC.MarkSwap.loops
#print axioms BOC.MarkSwap.corner
#print axioms BOC.MarkSwap.root
#print axioms BOC.MarkSwap.bound
#print axioms BOC.MarkSwap.sign
