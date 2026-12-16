import Mathlib

namespace BOC.HeightQuail

open Finset

theorem unitSum (t : ℝ) : 1+t^2-2*t = (1-t)^2 := by ring

theorem fiveWeights : 1 + (1/5:ℚ)^2 - 2/5 = 16/25 := by norm_num

theorem kernelMap {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (b : Q →+ P) (c : P →+ Q) (x : P) (y : Q) :
    (x + b y = 0 ∧ c x + y = 0) ↔ (x = b (c x) ∧ y = -(c x)) := by
  constructor
  · rintro ⟨h,g⟩
    have hy := eq_neg_of_add_eq_zero_left ((add_comm y (c x)).trans g)
    rw [hy, map_neg] at h
    exact ⟨sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h),hy⟩
  · rintro ⟨h,g⟩
    rw [g, map_neg]
    exact ⟨by rw [← h, add_neg_cancel],add_neg_cancel _⟩

theorem isolatedEdge {K : Type*} [Field K] (x y : K) :
    x+y = 0 ∧ y+x = 0 ↔ y = -x := by
  rw [add_comm y x, and_self, add_comm x y]
  exact eq_neg_iff_add_eq_zero.symm

theorem conflict (d : ℕ) (h : 2 ≤ d) : d ≤ d*(d-1) := by
  simpa using Nat.mul_le_mul_left d (show 1 ≤ d-1 by omega)

theorem degreeSum {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    ∑ i ∈ s, (if 2 ≤ d i then d i else 0) ≤ ∑ i ∈ s, d i*(d i-1) := by
  apply sum_le_sum
  intro i _
  split
  · exact conflict _ (by assumption)
  · omega

theorem truncatedLoss (k t c : ℝ) (ht : t ≤ k) (hc : k-t ≤ c)
    (u e : ℝ) (hu : 0 ≤ 1-u) (he : 1-u ≤ e) (ht0 : 0 ≤ t) :
    0 ≤ k-u*t ∧ k-u*t ≤ c+e*k := by
  have hh : 0 ≤ e := le_trans hu he
  constructor
  · nlinarith [mul_nonneg hu ht0]
  · nlinarith [mul_le_mul_of_nonneg_right he ht0, mul_le_mul_of_nonneg_left ht hh]

theorem aggregate (a k r c t g : ℝ) :
    (a*t+g*c) + k*(2*a*t+g*(a-r)) - (a*t+k*(2*a*t+g*a)) =
    g*(c-k*r) := by ring

theorem margin (w z m e n : ℝ) (hw : w ≥ m-n/2304)
    (hz : w-z ≤ n/4608) (he : -(n/4608) ≤ e) :
    -n/1152 ≤ z-m+e := by linarith

#print axioms unitSum
#print axioms fiveWeights
#print axioms kernelMap
#print axioms isolatedEdge
#print axioms conflict
#print axioms degreeSum
#print axioms truncatedLoss
#print axioms aggregate
#print axioms margin

end BOC.HeightQuail
