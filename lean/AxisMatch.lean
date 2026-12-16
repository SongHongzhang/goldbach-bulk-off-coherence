import Mathlib

namespace BOC.AxisMatch

theorem trunc {b i : ℝ} (hi : 0 ≤ i) (hb : 0 < b) :
    i - min i b ≤ i^2/b := by
  rw [le_div_iff₀ hb]
  rcases le_total i b with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left h hi]

theorem collision (n w a x : ℤ) (hx : 0 < x) (hy : x < n)
    (hz : 0 < x+a) (hu : x+a < w) (h : a ≠ 0) (g : a ≠ w-n) :
    0 ≠ -a ∧ 0 ≠ w-a ∧ n ≠ -a ∧ n ≠ w-a := by omega

theorem variance (p l : ℝ) (hl : 0 ≤ l) :
    l*p*(1-p) ≤ l*p := by nlinarith [mul_nonneg hl (sq_nonneg p)]

theorem scatter {α : Type*} [Fintype α] (x : α → ℝ) (d : ℝ)
    (h : ∑ i, x i = 0) :
    ∑ i, (x i + d)^2 = ∑ i, x i ^ 2 + Fintype.card α * d^2 := by
  simp_rw [add_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ]
  simp

theorem hall {m c e l r : ℝ} (h : m - e ≤ l+r) (g : l+r ≤ c) :
    m-e ≤ c := by linarith

theorem spread {s d m e : ℝ} (hm : 1/2 ≤ m) (he : 0 ≤ e)
    (hs : s ≤ m^2 + e) (hd : d*m^2 = s) :
    d ≤ 1+4*e := by
  have : 1/4 ≤ m^2 := by nlinarith
  apply le_of_mul_le_mul_right _ (by nlinarith : 0 < m^2)
  nlinarith [mul_le_mul_of_nonneg_right this he]

theorem logLoss {d e : ℝ} (hd : 0 < d) (h : d ≤ 1+4*e) :
    Real.log d ≤ 4*e := by linarith [Real.log_le_sub_one_of_pos hd]

theorem slope (x y : ℝ) :
    2*((2/3)*x+(1/3)*y) - ((1/3)*x+(2/3)*y) = x := by ring

theorem direction (u v s t c m : ℝ) :
    m + (u+(c^2-1)*s) - (v+(c^2-1)*t) - c^2*(s-t) =
    m + (u-s) - (v-t) := by ring

#print axioms trunc
#print axioms collision
#print axioms variance
#print axioms scatter
#print axioms hall
#print axioms spread
#print axioms logLoss
#print axioms slope
#print axioms direction

end BOC.AxisMatch
