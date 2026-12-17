import Mathlib

namespace BOC.HeightTurquoiseJay

theorem shared (q x y : ℕ) (hx : q ∣ x) (hy : q ∣ y) :
    q ∣ x+y := dvd_add hx hy

theorem maximal (p k j m : ℕ) (h : j < k) :
    p^(2*j+1) ∣ p^(2*k) * m :=
  dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _

theorem single (p x y : ℤ) (hx : ¬p ∣ x) (hy : p ∣ y) :
    ¬p ∣ x+y := fun h => hx ((dvd_add_left hy).mp h)

theorem geom {ι : Type*} [Fintype ι] (z : ℂ) (f : ι → ℂ)
    (h : ∑ i, f i = z * ∑ i, f i) (hz : z ≠ 1) : ∑ i, f i = 0 := by
  have e : (z-1)*∑ i, f i = 0 := by rw [sub_mul, ← h, one_mul, sub_self]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hz)

theorem factor {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i, a i*b i)^2 ≤ (∑ i, a i^2)*(∑ i, b i^2) :=
  Finset.sum_mul_sq_le_sq_mul_sq _ a b

theorem lower (d L : ℕ) (hd : 0 < d) (h : d ≤ L) :
    1 ≤ L / d := by
  rw [Nat.le_div_iff_mul_le hd, one_mul]
  exact h

theorem residual (n t e : ℝ) (hn : 0 < n) (ht : |t| ≤ e) :
    |(n+t)/n-1| ≤ e/n := by
  rw [add_div, div_self hn.ne', add_sub_cancel_left, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right ht hn.le

#print axioms shared
#print axioms maximal
#print axioms single
#print axioms geom
#print axioms factor
#print axioms lower
#print axioms residual

end BOC.HeightTurquoiseJay
