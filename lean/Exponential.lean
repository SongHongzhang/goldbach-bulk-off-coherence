import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace BOC.Exponential

noncomputable def weight (H s : ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else Real.exp (-s * (Real.log n / H))
  map_zero' := by simp

theorem mult (H s : ℝ) : (weight H s).IsMultiplicative := by
  constructor
  · simp [weight]
  · intro a b _
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [weight, coe_mk, ite_eq_right ha, ite_eq_right hb, ite_eq_right (mul_ne_zero ha hb),
      Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb),
      add_div, mul_add, Real.exp_add]

noncomputable def A (H : ℝ) (n : ℕ) (s : ℝ) :=
  ∑ d ∈ n.divisors, (μ d : ℝ) * Real.exp (-s * (Real.log d / H))

theorem factor (H s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    A H n s = ∏ p ∈ n.primeFactors, (1 - Real.exp (-s * (Real.log p / H))) := by
  have h := (mult H s).prodPrimeFactors_one_sub (weight H s) hn
  unfold A
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact sum_congr rfl fun d hd => by
      simp [weight, (Nat.pos_of_mem_divisors hd).ne']
  · exact prod_congr rfl fun p hp => by
      simp [weight, (Nat.prime_of_mem_primeFactors hp).ne_zero]

theorem nonneg {H s : ℝ} (hH : 0 < H) (hs : 0 ≤ s) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ A H n s := by
  rw [factor H s hn]
  apply prod_nonneg
  intro p hp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
      (div_nonneg (Real.log_nonneg hp') hH.le)))

theorem slope (H : ℝ) (n : ℕ) :
    HasDerivAt (A H n) (Λ n / H) 0 := by
  have point (d : ℕ) : HasDerivAt
      (fun s : ℝ => (μ d : ℝ) * Real.exp (-s * (Real.log d / H)))
      (-((μ d : ℝ) * log d) / H) 0 := by
    have step := (((hasDerivAt_id' (0 : ℝ)).neg.mul_const
      (Real.log d / H)).exp).const_mul (μ d : ℝ)
    simpa [log_apply, ← mul_div_assoc, neg_div] using step
  have step := HasDerivAt.sum (u := n.divisors) (fun d _ => point d)
  rw [← sum_div, sum_neg_distrib, sum_moebius_mul_log_eq, neg_neg] at step
  convert step using 1
  funext s
  simp only [A, Finset.sum_apply]

theorem region {u v : ℝ} (hu : 1/2 ≤ u) (hv : 1/2 ≤ v)
    (h : 17 ≤ 14*(u+v)+5*max u v) : 39/38 ≤ u+v := by
  rcases le_total u v with huv|hvu
  · rw [max_eq_right huv] at h
    linarith
  · rw [max_eq_left hvu] at h
    linarith

theorem support {u v s t : ℝ} (hu : 1/2 ≤ u) (hv : 1/2 ≤ v)
    (h : 17 ≤ 14*(u+v)+5*max u v) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s+t)/2 + min s t / 38 ≤ s*u+t*v := by
  have hp := mul_le_mul_of_nonneg_left (region hu hv h) (le_min hs ht)
  have h1 := mul_nonneg (sub_nonneg.mpr (min_le_left s t)) (sub_nonneg.mpr hu)
  have h2 := mul_nonneg (sub_nonneg.mpr (min_le_right s t)) (sub_nonneg.mpr hv)
  linarith

end BOC.Exponential

#print axioms BOC.Exponential.mult
#print axioms BOC.Exponential.factor
#print axioms BOC.Exponential.nonneg
#print axioms BOC.Exponential.slope
#print axioms BOC.Exponential.region
#print axioms BOC.Exponential.support
