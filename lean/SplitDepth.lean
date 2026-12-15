import Mathlib

namespace BOC.SplitDepth

open Finset

theorem disjointLayers (i j u K : ℕ) (hi : K < i) (hj : j ≤ u) (hu : u ≤ K) :
    j < i := lt_of_le_of_lt (hj.trans hu) hi

theorem primeBudget (z x n : ℝ) (k u : ℕ) (hz : 1 < z) (hk : z^k ≤ x)
    (hx : x ≤ 2*n) (hn : 2*n < z^(u+1)) : k ≤ u := by
  have h := (hk.trans hx).trans_lt hn
  by_contra! hh
  exact (not_le.mpr h) (pow_le_pow_right₀ hz.le hh)

theorem mixed (co cp ce le wp ae cc : ℝ)
    (hc : co = cp - ae - cc) (hw : wp = cp + ce + le) :
    co + ce = wp - ae - cc - le := by linarith

theorem combine (pp oo co cc err : ℝ)
    (h : pp = oo + 2*co + cc + err) (ce : ℝ) :
    pp - (oo - 2*ce) = 2*(co+ce) + cc + err := by linarith

theorem round (a b : ℝ) :
    |a * b - a * (⌊b⌋ : ℝ)| ≤ |a| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le b))]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [Int.lt_floor_add_one b])

theorem sumRound {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ i ∈ s, (a i * b i - a i * (⌊b i⌋ : ℝ))| ≤ ∑ i ∈ s, |a i| := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  exact sum_le_sum fun i _ => round _ _

theorem twoBlocks (H m u v a b : ℝ) (hm : 0 < m) :
    H^2/m * (m*u*v - 2*a*b) = (H*u)*(H*v) - 2*(H*a)*(H*b/m) := by
  field_simp

theorem budget : (0.5 + 2 * 0.000002 : ℝ) < 0.5001 ∧
    (1 - 1/10000 + 2 * 0.000002 : ℝ) < 1 := by norm_num

end BOC.SplitDepth
#print axioms BOC.SplitDepth.disjointLayers
#print axioms BOC.SplitDepth.primeBudget
#print axioms BOC.SplitDepth.mixed
#print axioms BOC.SplitDepth.combine
#print axioms BOC.SplitDepth.round
#print axioms BOC.SplitDepth.sumRound
#print axioms BOC.SplitDepth.twoBlocks
#print axioms BOC.SplitDepth.budget
