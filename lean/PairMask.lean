import Mathlib

noncomputable section
namespace BOC.PairMask
open Finset

theorem prime {a b : ℝ} (ha : a = -1) (hb : b = -1) :
    1 - a * b = 0 := by rw [ha,hb]; norm_num

theorem signed {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    0 ≤ 1 - a * b ∧ 1 - a * b ≤ 2 := by
  have h : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa using hb)
  have := abs_le.mp h
  constructor <;> linarith

theorem equalSum {ι : Type*} (s : Finset ι) (t : Finset ℤ)
    (v : ι → ℤ) (a : ι → ℝ) (h : ∀ i ∈ s, v i ∈ t) :
    (∑ n ∈ t, (∑ i ∈ s, if v i = n then a i else 0)^2) =
      ∑ i ∈ s, ∑ j ∈ s, if v j = v i then a i * a j else 0 := by
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp [ite_mul, mul_ite, h j hj, eq_comm]

theorem collision {d q x y r s u : ℤ}
    (he : d*x+r = d*y+s) (hr : q ∣ r+u) (hs : q ∣ s+u) :
    q ∣ d*(x-y) := by
  rw [show d*(x-y) = s+u-(r+u) by linear_combination he]
  exact dvd_sub hs hr

theorem collect {ι : Type*} (S : Finset ι) (T : Finset ℕ)
    (a : ι → ℝ) (b : ℕ → ι → ℝ) (h : ι → ℕ) (M : ℝ)
    (hb : ∀ q ∈ T, ∀ i ∈ S, |b q i| ≤ M)
    (hz : ∀ q ∈ T, ∀ i ∈ S, ¬q ∣ h i → b q i = 0) :
    |∑ q ∈ T, ∑ i ∈ S, a i * b q i| ≤
      ∑ i ∈ S, ((T.filter fun q => q ∣ h i).card : ℝ) * (|a i| * M) := by
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have aux : (∑ q ∈ T, a i*b q i) =
      ∑ q ∈ T.filter (fun q => q ∣ h i), a i*b q i := by
    rw [sum_filter]
    refine sum_congr rfl fun q hq => ?_
    split_ifs with h'
    · rfl
    · rw [hz q hq i hi h', mul_zero]
  rw [aux]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q hq => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb q (mem_filter.mp hq).1 i hi) (abs_nonneg _)

theorem removeGrid {a b A e : ℝ} (ha : |a| ≤ A) (hb : |b-a| ≤ e) :
    |b| ≤ A+e := by
  calc
    |b| = |a+(b-a)| := by ring_nf
    _ ≤ |a|+|b-a| := abs_add_le _ _
    _ ≤ _ := add_le_add ha hb

end BOC.PairMask
#print axioms BOC.PairMask.prime
#print axioms BOC.PairMask.signed
#print axioms BOC.PairMask.equalSum
#print axioms BOC.PairMask.collision
#print axioms BOC.PairMask.collect
#print axioms BOC.PairMask.removeGrid
