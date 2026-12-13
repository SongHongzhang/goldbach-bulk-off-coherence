import Mathlib

noncomputable section
namespace BOC.Law

abbrev P := Nat.Primes
def odds (p : P) : ℝ := 1 / ((p.val:ℝ) - 1)
def normalizer (A : Finset P) : ℝ := ∏ p ∈ A, (1 + odds p)
def term (x : ℕ) (D : Finset P) : ℝ :=
  if (∏ p ∈ D, p.val) ≤ x then ∏ p ∈ D, odds p else 0
def mass (A : Finset P) (x : ℕ) := ∑ D ∈ A.powerset, term x D
def cdf (A : Finset P) (x : ℕ) := mass A x / normalizer A

theorem odds_pos (p : P) : 0 < odds p := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  exact one_div_pos.mpr (by linarith)

theorem norm_pos (A : Finset P) : 0 < normalizer A :=
  Finset.prod_pos fun p _ => add_pos one_pos (odds_pos p)

theorem term_bounds (x : ℕ) (D : Finset P) :
    0 ≤ term x D ∧ term x D ≤ ∏ p ∈ D, odds p := by
  have h : 0 ≤ ∏ p ∈ D, odds p := Finset.prod_nonneg fun p _ => (odds_pos p).le
  unfold term
  split <;> simp [h]

theorem cdf_bounds (A : Finset P) (x : ℕ) : 0 ≤ cdf A x ∧ cdf A x ≤ 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun D _ => (term_bounds x D).1) (norm_pos A).le
  rw [cdf, div_le_one (norm_pos A), normalizer, Finset.prod_one_add]
  exact Finset.sum_le_sum fun D _ => (term_bounds x D).2

theorem insert_bounds (A : Finset P) (x : ℕ) (p : P) :
    cdf A x - 1 / (p.val:ℝ) ≤ cdf (insert p A) x ∧ cdf (insert p A) x ≤ cdf A x := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  by_cases hm : p ∈ A
  · rw [Finset.insert_eq_of_mem hm]
    exact ⟨sub_le_self _ (by positivity), le_rfl⟩
  have ho := odds_pos p
  have hn : normalizer (insert p A) = (1 + odds p) * normalizer A :=
    Finset.prod_insert hm
  have hmass : mass A x ≤ mass (insert p A) x ∧
      mass (insert p A) x ≤ (1+odds p)*mass A x := by
    unfold mass
    rw [Finset.sum_powerset_insert hm, add_mul, one_mul, Finset.mul_sum]
    constructor
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun D _ => (term_bounds x _).1)
    refine add_le_add le_rfl (Finset.sum_le_sum fun D hD => ?_)
    have hd : p ∉ D := fun h => hm (Finset.mem_powerset.mp hD h)
    unfold term
    rw [Finset.prod_insert hd, Finset.prod_insert hd]
    split
    · next h =>
        have h' := (Nat.le_mul_of_pos_left _ p.property.pos).trans h
        simp [h']
    · exact mul_nonneg ho.le (term_bounds x D).1
  have id : (1+odds p) * (1 - 1/(p.val:ℝ)) = 1 := by
    unfold odds
    field_simp
    ring
  have hc := (cdf_bounds A x).2
  have hp0 : 0 < (p.val:ℝ) := by linarith
  have hnorm := norm_pos A
  constructor
  · calc
      _ ≤ (1 - 1 / (p.val:ℝ)) * cdf A x := by
        nlinarith [mul_le_mul_of_nonneg_left hc (one_div_pos.mpr hp0).le]
      _ ≤ cdf (insert p A) x := by
        unfold cdf
        rw [hn, ← mul_div_assoc, le_div_iff₀ (by positivity),
          mul_comm (1+odds p), ← mul_assoc, div_mul_cancel₀ _ hnorm.ne']
        rw [mul_right_comm, mul_comm (1 - _), id, one_mul]
        exact hmass.1
  · unfold cdf
    rw [hn, div_le_iff₀ (by positivity), mul_comm (1+odds p), ← mul_assoc,
      div_mul_cancel₀ _ hnorm.ne', mul_comm]
    exact hmass.2

theorem union_bounds (A B : Finset P) (x : ℕ) :
    cdf A x - (∑ p ∈ B, 1 / (p.val:ℝ)) ≤ cdf (A ∪ B) x ∧
    cdf (A ∪ B) x ≤ cdf A x := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    rw [Finset.union_insert, Finset.sum_insert hp]
    obtain ⟨hl, hu⟩ := insert_bounds (A ∪ B) x p
    exact ⟨by linarith [ih.1], hu.trans ih.2⟩

theorem compare_sets (A B : Finset P) (x : ℕ) :
    cdf B x - (∑ p ∈ A \ B, 1 / (p.val:ℝ)) ≤ cdf A x := by
  have h := (union_bounds B (A \ B) x).1
  rw [Finset.union_sdiff_self_eq_union, Finset.union_comm] at h
  exact h.trans (union_bounds A B x).2

theorem prime_budget (A B : Finset P) (x : ℕ) (H : ℝ) (hH : 1 < H)
    (hc : ∀ p ∈ A \ B, H ≤ (p.val:ℝ))
    (hs : (∑ p ∈ A \ B, Real.log p.val) ≤ H) :
    cdf B x - 1 / Real.log H ≤ cdf A x := by
  have hp : 0 < H := by linarith
  have hl := Real.log_pos hH
  refine le_trans (sub_le_sub_left ?_ _) (compare_sets A B x)
  calc
    _ ≤ ∑ p ∈ A \ B, Real.log p.val / (H * Real.log H) := by
      refine Finset.sum_le_sum fun p h => ?_
      have hx := hc p h
      have hy := Real.log_le_log hp hx
      rw [div_le_div_iff₀ (hp.trans_le hx) (mul_pos hp hl), one_mul, mul_comm (Real.log _)]
      exact mul_le_mul hx hy hl.le (hp.trans_le hx).le
    _ ≤ H / (H * Real.log H) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hs (mul_pos hp hl).le
    _ = _ := by field_simp

end BOC.Law
#print axioms BOC.Law.cdf_bounds
#print axioms BOC.Law.insert_bounds
#print axioms BOC.Law.union_bounds
#print axioms BOC.Law.compare_sets
#print axioms BOC.Law.prime_budget
