import Mathlib

namespace BOC.BitPin

open Real

theorem aggregate {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (b : ℝ) (n : ℕ) :
    (∑ w : Fin n → {i // i ∈ s}, ∏ j, exp (b * u (w j))) =
      (∑ i ∈ s, exp (b * u i))^n := by
  classical
  conv_rhs => rw [← Finset.sum_attach]
  simp only [Finset.attach_eq_univ]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : {i // i ∈ s}) => exp (b * u i))]
  simp

theorem pigeon {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (m : ℝ) (h : ∀ i ∈ s, u i ≤ m) :
    (∑ i ∈ s, u i) ≤ s.card * m := by
  simpa using Finset.sum_le_sum h

theorem transmit (x y d l : ℝ) :
    (d-l) - (x*d + (1-y)*d) = (y-x)*d-l := by ring

theorem averageExp {ι : Type*} (s : Finset ι) (u : ι → ℝ) (c : ℝ)
    (h : ∑ i ∈ s, u i ≤ s.card * c) :
    s.card * exp (-c) ≤ ∑ i ∈ s, exp (-u i) := by
  by_cases hs : s.Nonempty
  · have q := Real.add_one_le_exp
    have h' := Finset.sum_le_sum (s := s) (fun i _ => q (c-u i))
    simp only [Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, sub_eq_add_neg, exp_add, ← Finset.mul_sum] at h'
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos c), mul_comm]
    simp only [Finset.sum_neg_distrib] at h'
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem concave {x y b : ℝ} (hb : 0 < b)
    (hx : 0 ≤ x) (h : x ≤ y) : x ^ b ≤ y ^ b := by
  exact Real.rpow_le_rpow hx h hb.le

theorem spread {ι : Type*} (s : Finset ι) (u : ι → ℝ) (a : ℝ)
    (h : ∀ i ∈ s, a ≤ u i) :
    s.card * exp a ≤ ∑ i ∈ s, exp (u i) := by
  simpa using Finset.sum_le_sum (s := s) (fun i hi => exp_le_exp.mpr (h i hi))

#print axioms aggregate
#print axioms pigeon
#print axioms transmit
#print axioms averageExp
#print axioms concave
#print axioms spread
end BOC.BitPin
