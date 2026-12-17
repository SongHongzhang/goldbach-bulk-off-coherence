import Mathlib

namespace BOC.HeightCanadaJay

open Finset

theorem radix (b : ℕ) (hb : 2 ≤ b) (m d : ℕ) (h : d < b^m) :
    ∃ a : ℕ → ℕ, (∀ i, a i < b) ∧ ∑ i ∈ range m, a i * b^i = d := by
  induction m generalizing d with
  | zero =>
    simp only [pow_zero] at h
    exact ⟨fun _ => 0, fun _ => by change 0 < b; omega, by simp [show d = 0 by omega]⟩
  | succ m ih =>
    have hp : 0 < b := by omega
    rw [pow_succ] at h
    obtain ⟨a, ha, e⟩ := ih (d/b) ((Nat.div_lt_iff_lt_mul hp).mpr h)
    refine ⟨fun i => if i = 0 then d%b else a (i-1), ?_, ?_⟩
    · intro i
      dsimp
      split
      · exact Nat.mod_lt d hp
      · exact ha _
    · rw [sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, mul_one]
      simp_rw [pow_succ, ← mul_assoc]
      rw [← sum_mul, e, mul_comm, add_comm]
      exact Nat.mod_add_div d b

theorem vanish (b : ℤ) (i : ℕ) : b*b^i - b^(i+1) = 0 := by ring

theorem cost (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    b^2 + 1 + a^2 ≤ 2*b^2+1 := by nlinarith

theorem allocate (m q b r l : ℝ) (hb : 0 < b) (hm : m ≤ q/b+l)
    (h : q ≤ (r-l)*b) : m ≤ r := by
  have := (div_le_iff₀ hb).mpr h
  linarith

theorem heightDifference (q r l : ℝ) (hr : 0 < r) (hl : l < r) :
    q/(r-l)-q/r = q*l/(r*(r-l)) := by
  have : 0 < r-l := by linarith
  field_simp; ring

theorem weight (y z : ℝ) (hy : 0 < y) (hz : z < y) :
    (3-z)/(y*(y-z))-3/y^2 = z*(3-y)/(y^2*(y-z)) := by
  have : 0 < y-z := by linarith
  field_simp; ring

#print axioms radix
#print axioms vanish
#print axioms cost
#print axioms allocate
#print axioms heightDifference
#print axioms weight

end BOC.HeightCanadaJay
