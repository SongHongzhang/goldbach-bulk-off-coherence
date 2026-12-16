import Mathlib

namespace BOC.HeightOpal

open Finset

theorem interval (i x y : ℕ) (hi : i ≤ 3) (hy : 3-i ≤ y) :
    (3 ≤ x+y) ↔ ∃ s : ℕ, s ≤ i ∧ s ≤ x ∧ 3-s ≤ y := by
  constructor
  · intro h
    exact ⟨3-y, by omega⟩
  · rintro ⟨s, hs, hx, ht⟩
    omega

theorem neighbor (i x y s t : ℕ) (hs : s ≤ i ∧ s ≤ x ∧ 3-s ≤ y)
    (ht : t ≤ i ∧ t ≤ x ∧ 3-t ≤ y) (hne : s ≠ t) :
    (s+1 ≤ i ∧ s+1 ≤ x ∧ 3-(s+1) ≤ y) ∨
    (0 < s ∧ s-1 ≤ i ∧ s-1 ≤ x ∧ 3-(s-1) ≤ y) := by omega

theorem forbid (D p R : ℕ) (h : p ∣ D) (hd : D ≤ 144*R^6)
    (hp : 144*R^6 < p) : D = 0 := by
  by_contra hn
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h
  omega

theorem logMean {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (hs : 0 < (s.card : ℝ)) :
    (∑ i ∈ s, Real.log (f i)) ≤
      (s.card : ℝ) * Real.log ((∑ i ∈ s, f i) / s.card) := by
  let a := (∑ i ∈ s, f i) / (s.card : ℝ)
  have hne : s.Nonempty := card_pos.mp (by exact_mod_cast hs)
  have ha : 0 < a := div_pos (sum_pos hf hne) hs
  have hsum := sum_le_sum (s := s) (f := fun i => Real.log (f i) - Real.log a)
    (g := fun i => f i / a - 1) (by
      intro i hi
      rw [← Real.log_div (hf i hi).ne' ha.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hf i hi) ha))
  have he : (∑ i ∈ s, f i) / a = s.card := by
    apply (div_eq_iff ha.ne').mpr
    unfold a
    field_simp
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, he, mul_one] at hsum
  exact sub_nonpos.mp (by simpa only [sub_self] using hsum)

theorem copies (r a E F c d : ℝ) (hr : 0 ≤ r)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (he : E ≤ c) (hf : F ≤ a*d) :
    0 ≤ r*E+F ∧ r*E+F ≤ r*c+a*d :=
  ⟨by positivity, add_le_add (mul_le_mul_of_nonneg_left he hr) hf⟩

theorem restore (J W M t e o : ℝ) (hJ : J = W - M - t - o + e)
    (hw : M-1/2304 ≤ W) (ht : t ≤ 1/2^21) (ho : o ≤ 1/8192)
    (he : |e| ≤ 1/4608) : -1/1152 ≤ J := by
  linarith [(abs_le.mp he).1]

#print axioms interval
#print axioms neighbor
#print axioms forbid
#print axioms logMean
#print axioms copies
#print axioms restore

end BOC.HeightOpal
