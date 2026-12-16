import Mathlib

namespace BOC.HeightGram

theorem support {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (h : ∀ i, x i = 0 ∨ y i = 0) : ∑ i, x i * y i = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact mul_eq_zero.mpr (h i)

theorem moment {ι : Type*} [Fintype ι] (f : ι → ℝ) (u : ℝ)
    (hn : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ u) :
    ∑ i, (f i)^2 ≤ u * ∑ i, f i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hu i) (hn i)

theorem distinctCost (s d b c : ℝ) (hd : s^2 ≤ d*b)
    (h : 0 < b) (hc : c ≤ s) (hp : 0 ≤ c) : c^2 / b ≤ d := by
  rw [div_le_iff₀ h]
  nlinarith

theorem shared {a b p t q r n : ℤ} (h : n = a*p+q) (g : n+t = b*p+r) :
    r = q+(a-b)*p+t := by linarith

theorem offset {a b p t : ℤ} (ht : t ≠ 0) (hs : |t| < p) :
    (a-b)*p+t ≠ 0 := by
  rw [abs_lt] at hs
  intro h
  rcases lt_trichotomy (a-b) 0 with h1 | h1 | h1
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show a-b+1 ≤ 0 by omega)
      (show 0 ≤ p by omega)]
  · rw [h1, zero_mul, zero_add] at h
    exact ht h
  · nlinarith [mul_nonneg (show 0 ≤ a-b-1 by omega) (show 0 ≤ p by omega)]

theorem twoSides (p q t L e : ℝ) (h : L ≤ p)
    (ht : t = p-q) (hu : t ≤ e) : L-e ≤ q := by linarith

theorem compress {ι : Type*} [Fintype ι] (s : Finset ι) (a b d : ι → ℝ)
    (h : ∀ i ∈ s, a i - b i ≤ d i) (hp : ∀ i, 0 ≤ d i) :
    (∑ i ∈ s, a i) - ∑ i ∈ s, b i ≤ ∑ i, d i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum h).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hp i))

#print axioms support
#print axioms moment
#print axioms distinctCost
#print axioms shared
#print axioms offset
#print axioms twoSides
#print axioms compress
end BOC.HeightGram
