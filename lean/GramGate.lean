import Mathlib

namespace BOC.GramGate

theorem diagonal {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∑ i ∈ s, a i = 1) :
    1 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have hc : (0 : ℝ) < s.card := by
    by_contra! h
    have he : s = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast le_antisymm h (by positivity))
    simp [he] at ha
  have h := Finset.sum_nonneg (s := s) (fun i _ => sq_nonneg ((s.card : ℝ) * a i - 1))
  simp only [sub_sq, mul_pow, mul_one, one_pow, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ha, Finset.sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hc
  nlinarith

theorem pair (x y : ℝ) :
    1 - Real.cos (x-y) ≤ 2 * ((1 - Real.cos x) + (1 - Real.cos y)) := by
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y,
    sq_nonneg (Real.cos x + Real.cos y - 2), sq_nonneg (Real.sin x + Real.sin y)]

end BOC.GramGate
#print axioms BOC.GramGate.diagonal
#print axioms BOC.GramGate.pair
