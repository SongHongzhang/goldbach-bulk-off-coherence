import Mathlib

namespace BOC.BlockSign
open Finset

theorem first {a : ℕ → ℝ} (h : a 0 = 1)
    (rec : ∀ n : ℕ, ((n : ℝ)+1) * a (n+1) = -∑ i ∈ range (n+1), a i) :
    a 1 = -1 := by
  simpa [h] using rec 0

theorem tail {a : ℕ → ℝ}
    (rec : ∀ n : ℕ, ((n : ℝ)+1) * a (n+1) = -∑ i ∈ range (n+1), a i)
    (n : ℕ) : a (n+2) = 0 := by
  induction n with
  | zero =>
    have h := rec 1
    rw [sum_range_succ] at h
    norm_num at h
    have h0 := rec 0
    norm_num at h0
    linarith
  | succ n ih =>
    have h := rec (n+2)
    rw [sum_range_succ, ih, add_zero, ← rec (n+1), ih, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem gap {n k : ℕ} (hn : Odd n) {s : ℝ}
    (hu : s ≤ (n : ℝ)/2 + 1/8) (hc : |s - k| ≤ 1/16) :
    s ≤ (n : ℝ)/2 - 7/16 := by
  obtain ⟨m,hm⟩ := hn
  rw [hm] at hu ⊢
  push_cast at hu ⊢
  have h := abs_le.mp hc
  have hkm : (k : ℝ) < m+1 := by linarith
  have hk : k < m+1 := by exact_mod_cast hkm
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
  linarith

theorem unique {d q x y n : ℕ} (hc : Nat.Coprime d q)
    (hx : d ∣ x) (hy : d ∣ y) (hqx : q ∣ n-x) (hqy : q ∣ n-y)
    (hyn : y ≤ n) (hxy : x ≤ y) (short : y-x < d*q) :
    x = y := by
  have hq : q ∣ y-x := by
    rw [show y-x = n-x-(n-y) by omega]
    exact Nat.dvd_sub hqx hqy
  have hdq := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hy hx) hq
  by_contra hn
  exact (not_le.mpr short) (Nat.le_of_dvd (by omega) hdq)

theorem sign {a b z : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hz : z = 1 - a*b) : 0 ≤ z ∧ z ≤ 2 := by
  have he : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa using hb)
  have := abs_le.mp he
  constructor <;> linarith

end BOC.BlockSign
#print axioms BOC.BlockSign.first
#print axioms BOC.BlockSign.tail
#print axioms BOC.BlockSign.gap
#print axioms BOC.BlockSign.unique
#print axioms BOC.BlockSign.sign
