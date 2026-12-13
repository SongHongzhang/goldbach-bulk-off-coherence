import Mathlib

namespace BOC.Mark

def alt (r t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (r+1), (-1)^j * (t.choose j : ℤ)

def cap (r t : ℕ) : ℤ := alt (r+1) t + t.choose (r+1)

theorem zero_marks (r : ℕ) : alt r 0 = 1 := by
  induction r with
  | zero => simp [alt]
  | succ r ih =>
    unfold alt at *
    rw [Finset.sum_range_succ, ih, Nat.choose_eq_zero_of_lt (by omega : 0 < r + 1)]
    simp

theorem many_marks (r t : ℕ) (hr : Odd r) :
    alt r (t+1) = -(t.choose r : ℤ) := by
  unfold alt
  rw [Int.alternating_sum_range_choose_eq_choose, hr.neg_one_pow, neg_one_mul]

theorem vanish (r t : ℕ) (hp : 1 ≤ t) (ht : t ≤ r) : alt r t = 0 := by
  obtain _ | t := t
  · omega
  unfold alt
  rw [Int.alternating_sum_range_choose_eq_choose, Nat.choose_eq_zero_of_lt (by omega : t < r)]
  simp

theorem abs_cap (r t : ℕ) (hr : Odd r) : |alt r t| ≤ cap r t := by
  obtain _ | t := t
  · simp [zero_marks, cap, Nat.choose_eq_zero_of_lt (by omega : 0 < r + 1)]
  rw [many_marks r t hr, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
  unfold cap alt
  rw [Int.alternating_sum_range_choose_eq_choose, pow_succ, hr.neg_one_pow,
    Nat.choose_succ_succ]
  push_cast
  linarith [Int.natCast_nonneg (t.choose (r+1))]

theorem pair_cap (r s t : ℕ) (hr : Odd r) :
    |alt r s * alt r t| ≤ cap r s * cap r t := by
  rw [abs_mul]
  exact mul_le_mul (abs_cap r s hr) (abs_cap r t hr) (abs_nonneg _)
    ((abs_nonneg _).trans (abs_cap r s hr))

def residual (r : ℕ) (marks : Finset ℕ) (W x : ℕ) : ℤ :=
  (if Nat.Prime x then 1 else 0) -
  if x.Coprime W then alt r ((marks.filter fun p => p ∣ x).card) else 0

theorem prime_vanish (r : ℕ) (marks : Finset ℕ) (W x : ℕ)
    (hx : x.Prime) (hw : x.Coprime W) (hm : ∀ p ∈ marks, 1 < p ∧ p < x) :
    residual r marks W x = 0 := by
  have he : (marks.filter fun p => p ∣ x) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hp
    exact (Nat.dvd_prime hx).mp hd |>.elim (hm p hmem).1.ne' (hm p hmem).2.ne
  unfold residual
  rw [he, Finset.card_empty, zero_marks]
  split_ifs
  rfl

theorem shifted_identity (a : ℤ → ℝ) (m d x : ℤ) :
    (a (x+d) - a x) * (a (m-x-d) - a (m-x)) =
    (a (x+d) * a (m-(x+d)) + a x * a (m-x)) -
      (a (x+d) * a ((m+d)-(x+d)) + a x * a ((m-d)-x)) := by
  rw [show m-(x+d) = m-x-d by omega, show m+d-(x+d) = m-x by omega,
      show m-d-x = m-x-d by omega]
  ring

end BOC.Mark
#print axioms BOC.Mark.zero_marks
#print axioms BOC.Mark.many_marks
#print axioms BOC.Mark.vanish
#print axioms BOC.Mark.abs_cap
#print axioms BOC.Mark.pair_cap
#print axioms BOC.Mark.prime_vanish
#print axioms BOC.Mark.shifted_identity
