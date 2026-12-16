import Mathlib

namespace BOC.AxisAnn

theorem truncate (u : ℕ → ℝ) (T : ℕ) :
    (∑ k ∈ Finset.Ioc 0 T, u k) - (∑ k ∈ Finset.Ioc 0 (T/2), u k)
    = ∑ k ∈ Finset.Ioc (T/2) T, u k := by
  rw [sub_eq_iff_eq_add, add_comm]
  exact (Finset.sum_Ioc_consecutive u (Nat.zero_le _) (Nat.div_le_self T 2)).symm

theorem even (x : ℝ) {k : ℝ} (hk : 0 < k) :
    x/(2*k)-x/k = -x/(2*k) := by field_simp; ring

theorem shift (u : ℕ → ℝ) (s : ℕ) (h : u s = u 0) :
    (∑ j ∈ Finset.range s, u (j+1)) = ∑ j ∈ Finset.range s, u j := by
  apply add_right_cancel (b := u 0)
  rw [← Finset.sum_range_succ', Finset.sum_range_succ, h]

theorem orbit (s j : ℕ) (hj : j ≤ s) :
    2^j * 2^(s-j) = (2:ℕ)^s := by rw [← pow_add, Nat.add_sub_of_le hj]

theorem ratio {x y b t : ℝ} (h : x^2 ≤ b) (k : y^2 ≤ b*t^2)
    (hb : 0 ≤ b) (ht : 0 ≤ t) : x*y ≤ b*t := by
  have hh := mul_le_mul h k (sq_nonneg y) hb
  nlinarith [mul_nonneg hb ht]

theorem geometric {x r : ℝ} (hr : 0 ≤ r) (h : r < 1) (hx : 0 ≤ x)
    (s : ℕ) : x * ∑ j ∈ Finset.range s, r^j ≤ x/(1-r) := by
  rw [le_div_iff₀ (by linarith), mul_assoc]
  have he := geom_sum_mul r s
  have ht : (∑ j ∈ Finset.range s, r^j)*(1-r) = 1-r^s := by linarith
  rw [ht]
  nlinarith [pow_nonneg hr s]

theorem target {d x u a y : ℝ} (h : d + x ≥ u + 2*a) (he : |x-y| ≤ a) :
    d+y ≥ u+a := by linarith [(abs_le.mp he).2]

#print axioms truncate
#print axioms even
#print axioms shift
#print axioms orbit
#print axioms ratio
#print axioms geometric
#print axioms target

end BOC.AxisAnn
