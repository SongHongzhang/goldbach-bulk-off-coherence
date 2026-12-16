import Mathlib

namespace BOC.HeightKite

open Finset

def pick (x y c s : ℤ) : ℤ := x + (1-x)*(1-c)*s - (x-y)*c*(1-s)

theorem swap (x y c s : ℤ) :
    pick x y c s - pick x y s c = (s-c)*(1-y) := by
  unfold pick
  ring

theorem same (x y c : ℤ) (hc : c*c = c) : pick x y c c = x := by
  unfold pick
  linear_combination (2*x-y-1)*hc

theorem size (c s : ℕ) (hc : c ≤ 1) (hs : s ≤ 1) :
    (2 + 2*(1-c)*s - c*(1-s))*2^c = 2*2^s := by
  interval_cases c <;> interval_cases s <;> decide

theorem productSize {ι : Type} (u : Finset ι) (c s : ι → ℕ)
    (hc : ∀ i ∈ u, c i ≤ 1) (hs : ∀ i ∈ u, s i ≤ 1) :
    (∏ i ∈ u, (2 + 2*(1-c i)*s i - c i*(1-s i))) * 2^(∑ i ∈ u, c i) =
      2^u.card * 2^(∑ i ∈ u, s i) := by
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  rw [← prod_const (s := u) (b := (2:ℕ)), ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => size _ _ (hc i hi) (hs i hi)

theorem triple (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    6*a*b*c ≤ (a+b+c)^3 := by
  have h : 0 ≤ a^3+b^3+c^3+3*(a^2*b+a*b^2+a^2*c+a*c^2+b^2*c+b*c^2) := by
    positivity
  linarith

theorem retained (bad lost : ℝ) (hb : bad ≤ 1/4)
    (hl : lost ≤ bad + 2/3*(1-bad)) : 1/4 ≤ 1-lost := by linarith

theorem logCost (x : ℝ) (h : 1/4 ≤ x) (hu : x ≤ 1) :
    -Real.log x ≤ 4*(1-x) := by
  have hp : 0 < x := by linarith
  rw [← Real.log_inv]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

theorem direction (z z₀ e : ℝ) (he : 0 ≤ e) (h : z = z₀ + e) :
    z₀ ≤ z ∧ z-z₀ ≤ e := by constructor <;> linarith

theorem finish (W M E J : ℝ) (hw : M - 1/2304 ≤ W)
    (he : |E| ≤ 1/2304) (hj : J = W - M + E) :
    -1/1152 ≤ J := by linarith [(abs_le.mp he).1]

#print axioms swap
#print axioms same
#print axioms size
#print axioms productSize
#print axioms triple
#print axioms retained
#print axioms logCost
#print axioms direction
#print axioms finish

end BOC.HeightKite
