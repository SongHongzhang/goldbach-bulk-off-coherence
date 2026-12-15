import Mathlib

namespace BOC.LockMass

theorem unique (L x T n : ℕ) (hx : x ≤ n) (h : n < L*T)
    (hL : x = L ∨ L*T ≤ x) : x = L := by
  omega

theorem separate (x y a b w k q : ℤ) (h : x + y = w + k*q)
    (g : a + b = w) (hk : k ≠ 0) (hq : q ≠ 0) (ha : x = a) : y ≠ b := by
  intro hb
  apply mul_ne_zero hk hq
  linarith

theorem common (x y b w k q p : ℤ) (h : x + y = w + k*q)
    (g : x + b = w) (hp : Prime p) (hy : p ∣ y) (hb : p ∣ b)
    (hq : ¬p ∣ q) : p ∣ k := by
  have e : k*q = y-b := by linarith
  have hh : p ∣ k*q := by rw [e]; exact dvd_sub hy hb
  exact (hp.dvd_or_dvd hh).resolve_right hq

theorem missing (m u z a b e total overlap : ℝ)
    (ht : m^2 - e ≤ total) (ho : overlap ≤ a + b + e)
    (ha : a ≤ u^2 + e) (hb : b ≤ 2*m*z + e) :
    m^2 - u^2 - 2*m*z - 4*e ≤ total - overlap := by
  linarith

theorem tilt (σ a b e : ℝ) (hs : |σ| = 1) (hb : |b| ≤ e) :
    |(a^2 - σ*b^2) - a^2| ≤ e^2 := by
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, hs, one_mul, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

theorem normCost {ι : Type*} (s : Finset ι) (z y : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hy : ∀ i ∈ s, y i = 0) :
    ∑ i ∈ s, |z i - y i| = ∑ i ∈ s, z i := by
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [hy i hi, sub_zero, abs_of_nonneg (hz i hi)]

end BOC.LockMass
#print axioms BOC.LockMass.unique
#print axioms BOC.LockMass.separate
#print axioms BOC.LockMass.common
#print axioms BOC.LockMass.missing
#print axioms BOC.LockMass.tilt
#print axioms BOC.LockMass.normCost
