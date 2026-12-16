import Mathlib

namespace BOC.HeightLarch

open Finset

theorem evenPair (x : ℝ) (i j : ℕ) (h : Even (i+j)) (hx : x^2 = 1) :
    x^i * x^j = 1 := by
  rw [← pow_add]
  obtain ⟨l, hl⟩ := h
  rw [hl, ← two_mul, pow_mul,hx,one_pow]

theorem oddPair (x : ℝ) (i : ℕ) (h : Odd i) :
    (x^i + (-x)^i)/2 = 0 := by
  rw [h.neg_pow]
  ring

theorem noLinear (s : ℕ) (x : ℝ) (hs : 0 < s) :
    (s:ℝ)^2 * (x / s)^2 = x^2 := by
  field_simp

theorem pairSelection (m b : ℝ) (hm : 2*m*b ≤ 1) :
    1 + (m*b)^2 * (1/(1-m*b)) ≤ 1+2*(m*b)^2 := by
  have a : 0 < 1-m*b := by nlinarith
  have d : 1/(1-m*b) ≤ 2 := by rw [div_le_iff₀ a]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg (m*b))]

theorem traceStep (j r : ℕ) (w x : ℝ) (hw : 1 ≤ w) (hj : r ≤ j) :
    w^r * |x| ≤ w^j * |x| :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw hj) (abs_nonneg _)

theorem traceSaving (s r S : ℝ) (hs : 2 ≤ s) (hr : 0 < r)
    (h : 8*r ≤ S) :
    r * Real.log (2*s) - s*S ≤ -(s*S/2) := by
  have e := Real.log_le_sub_one_of_pos (by linarith : 0 < 2*s)
  nlinarith [mul_le_mul_of_nonneg_left e hr.le,
    mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ s)]

theorem meanSign {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ)
    (h : ∑ i, v i < Fintype.card ι * t) : ∃ i, v i < t := by
  by_contra! e
  have k : ∑ _ : ι, t ≤ ∑ i, v i := sum_le_sum fun i _ => e i
  simp only [sum_const,card_univ,nsmul_eq_mul] at k
  linarith

#print axioms evenPair
#print axioms oddPair
#print axioms noLinear
#print axioms pairSelection
#print axioms traceStep
#print axioms traceSaving
#print axioms meanSign

end BOC.HeightLarch
