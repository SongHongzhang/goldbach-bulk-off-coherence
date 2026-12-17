import Mathlib

namespace BOC.HeightGrayJay

theorem constantSum {n : ℕ} (f : ZMod n → ℝ) [NeZero n] (w : ZMod n) :
    ∑ z : ZMod n, f (w + z) = ∑ z : ZMod n, f z := by
  exact Equiv.sum_comp (Equiv.addLeft w) f

theorem recover {n : ℕ} [NeZero n] (f : ZMod n → ℝ) (w : ZMod n) :
    f w = (∑ z : ZMod n, f z) -
      ∑ z ∈ (Finset.univ.erase (0 : ZMod n)), f (w+z) := by
  rw [eq_sub_iff_add_eq, ← constantSum f w]
  simp

theorem witness (p k a b : ℤ) (hp : k^2 ≤ p) (hk : 1 ≤ k)
    (ha : |a| < k) (hb : |b| < k) (hd : p ∣ a-k*b) : a = 0 := by
  have hu : |a-k*b| < p := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_of_pos (show 0 < k by omega)]
    have h : |b| ≤ k-1 := by omega
    nlinarith
  have he : a-k*b = 0 := by
    by_contra h
    have hdv : p ∣ |a-k*b| := by
      rcases le_total 0 (a-k*b) with hq | hq
      · rwa [abs_of_nonneg hq]
      · rw [abs_of_nonpos hq]; exact dvd_neg.mpr hd
    have hv := Int.le_of_dvd (abs_pos.mpr h) hdv
    omega
  by_cases h : b = 0
  · simpa [h] using he
  have hb' : 1 ≤ |b| := by have := abs_pos.mpr h; omega
  rw [sub_eq_zero.mp he, abs_mul, abs_of_pos (show 0 < k by omega)] at ha
  nlinarith

theorem gapBudget (p k : ℕ) (h : p < (k+1)^2) : p/(k+1) ≤ k := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), ← pow_two]
  exact h

theorem powerObstruction (x y d : ℤ) (h : d ∣ y) (hx : ¬ d ∣ x) :
    ¬ d ∣ x+y := by
  exact fun g => hx ((dvd_add_left h).mp g)

theorem slope (a b s w : ℤ) :
    a*(w+s)+b*w = (a+b)*w+a*s := by ring

#print axioms constantSum
#print axioms recover
#print axioms witness
#print axioms gapBudget
#print axioms powerObstruction
#print axioms slope

end BOC.HeightGrayJay
