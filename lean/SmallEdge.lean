import Mathlib

namespace BOC.SmallEdge
open Finset

theorem reserve {m x : ℕ} (hx : x < m + 2) (hy : 1 ≤ x) :
    x - 1 ≤ m := by omega

theorem polyBound (k : ℕ) : ((k:ℝ)+1)^2 ≤ 4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ (4:ℝ) k, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem low {k : ℕ} {a L : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ L)
    (h : 8*L*a ≤ 1/2) :
    ((k:ℝ)+2)^2 * (2*L)^(k+1) * a^(k+1) ≤ 8*L*a * (1/2)^k := by
  calc
    _ ≤ 4^(k+1) * (2*L)^(k+1) * a^(k+1) := by
      have hc : ((k:ℝ)+2)^2 ≤ 4^(k+1) := by
        convert polyBound (k+1) using 1
        push_cast
        ring
      gcongr
    _ = 8*L*a * (8*L*a)^k := by rw [← mul_pow, ← mul_pow, pow_succ]; ring
    _ ≤ _ := by gcongr

theorem high {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) {d k : ℕ} (hd : d < k) :
    a^k ≤ a*a^d := by
  rw [← pow_succ']
  exact pow_le_pow_of_le_one h.1 h.2 hd

theorem row {z t a : ℝ} (hz : z ∈ Set.Icc (0:ℝ) a)
    (ht : t ∈ Set.Icc (0:ℝ) a) (i j : ℕ) :
    z^i*t^j ≤ a^(i+j) := by
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ hz.1 hz.2 _) (pow_le_pow_left₀ ht.1 ht.2 _)
    (pow_nonneg ht.1 _) (pow_nonneg (hz.1.trans hz.2) _)

theorem perturb {u v e f : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : u ≤ e) (hf : v ≤ f) :
    -f ≤ u-v ∧ u-v ≤ e := by constructor <;> linarith

theorem one {a b s x : ℝ} (h : a+b ≤ s)
    (hx : 0 ≤ x) : a*x+b*x ≤ s*x := by nlinarith

theorem lower {d s a b : ℝ} (h : s*a ≤ d) (he : b ≤ s*a/2) :
    s*a/2 ≤ d-b := by linarith

end BOC.SmallEdge
#print axioms BOC.SmallEdge.reserve
#print axioms BOC.SmallEdge.polyBound
#print axioms BOC.SmallEdge.low
#print axioms BOC.SmallEdge.high
#print axioms BOC.SmallEdge.row
#print axioms BOC.SmallEdge.perturb
#print axioms BOC.SmallEdge.one
#print axioms BOC.SmallEdge.lower
