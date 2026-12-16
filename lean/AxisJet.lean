import Mathlib

namespace BOC.AxisJet
open Finset

open Polynomial

variable {K : Type*} [Field K]

theorem translate {z a b : K} (hz : z ≠ 0) :
    z*a = z*b ↔ a = b := mul_right_inj' hz

theorem select {z : K} {q N : ℕ} (hN : 0 < N) (hq : 0 < q)
    (hv : z = 0 ∨ z^q = 1) [DecidableEq K] :
    (1-z^q)^N = if z = 0 then 1 else 0 := by
  split
  next h => simp [h, zero_pow hq.ne']
  next h => simp [hv.resolve_left h, zero_pow hN.ne']

theorem joined (R C a b : K[X]) : R*a + R*C*b = R*(a+C*b) := by ring

theorem quotient (C a : K[X]) :
    a % C + C * (a / C) = a := EuclideanDomain.mod_add_div a C

theorem full {R H : K[X]} (h : IsCoprime R H) (hh : H ≠ 0) (x : K[X]) :
    ∃ y : K[X], y.degree < H.degree ∧ H ∣ (x - R*y) := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨(a*x) % H, Polynomial.degree_mod_lt _ hh, ?_⟩
  refine ⟨b*x + R * ((a*x)/H), ?_⟩
  linear_combination -x*e - R*(quotient H (a*x))

theorem missing {R H z : K[X]} (h : IsCoprime R H) (hz : z.degree < H.degree)
    (he : H ∣ R*z) : z = 0 := by
  have hd : H ∣ z := h.symm.dvd_of_dvd_mul_left he
  by_contra k
  exact (not_le.mpr hz) (Polynomial.degree_le_of_dvd hd k)

theorem defect (s t a b : ℕ) :
    (s+t)-min (s+t) (a+b) = (s+t)-(a+b) := by omega

theorem test (s a p q : ℕ) : s+p ≤ a+q ↔ (p:ℤ)-q ≤ (a:ℤ)-s := by omega

theorem truncate {k D : ℝ} (hk : 0 ≤ k) (hd : 0 < D) :
    0 ≤ k-min k D ∧ k-min k D ≤ k^2/D := by
  constructor
  · exact sub_nonneg.mpr (min_le_left _ _)
  · rw [le_div_iff₀ hd]
    rcases le_total k D with h|h
    · rw [min_eq_left h, sub_self, zero_mul]; exact sq_nonneg _
    · rw [min_eq_right h]; nlinarith [mul_nonneg hk (sub_nonneg.mpr h)]

#print axioms translate
#print axioms select
#print axioms joined
#print axioms quotient
#print axioms full
#print axioms missing
#print axioms defect
#print axioms test
#print axioms truncate

end BOC.AxisJet
