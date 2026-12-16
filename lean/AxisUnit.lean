import Mathlib

namespace BOC.AxisUnit

theorem telescope {K : Type*} [CommRing K] (u : K) (s : ℕ) :
    (1-u) * (∏ i ∈ Finset.range s, (1+u^(2^i))) = 1-u^(2^s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ 2 s, pow_mul]
    ring

theorem orbit {K : Type*} [Field K] {u : K} {s : ℕ} (h : u^(2^s) = u)
    (hne : u ≠ 1) : (∏ i ∈ Finset.range s, (1+u^(2^i))) = 1 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hne))
  rw [telescope, h, mul_one]

theorem fixed {K : Type*} [Field K] (s : ℕ) :
    (∏ i ∈ Finset.range s, (1+(1:K)^(2^i))) = 2^s := by
  simp [one_add_one_eq_two]

theorem cycle {K : Type*} [Field K] [DecidableEq K] (u : K) (s : ℕ) (h : u^(2^s) = u) :
    (∏ i ∈ Finset.range s, (1+u^(2^i))) =
      if u = 1 then (2 : K)^s else 1 := by
  split
  · rename_i hu
    rw [hu, fixed]
  · rename_i hu
    exact orbit h hu

theorem normShift {l k : ℤ} (hl : 0 ≤ l) (hk : 0 ≤ k) {c : ℤ}
    (hc : c = 0 ∨ c = 1) : 0 ≤ l+k-l*c := by
  rcases hc with hc|hc <;> rw [hc] <;> simp <;> omega

theorem gap {scale A B C M : ℝ} (hs : 0 < scale) (h : A ≤ scale * B) (hb : B+M/2 ≤ C) :
    scale*M/2 ≤ scale*C - A := by nlinarith

theorem slack {L M a : ℝ} (hl : 0 < L) (ha : 0 < a) (h : 2*L ≤ M) :
    a ≤ a/L*M/2 := by
  field_simp
  nlinarith

theorem exponent (c k L : ℤ) :
    2*(L*c)-k = L*c - (k-L*c) := by ring

#print axioms telescope
#print axioms orbit
#print axioms fixed
#print axioms cycle
#print axioms normShift
#print axioms gap
#print axioms slack
#print axioms exponent

end BOC.AxisUnit
