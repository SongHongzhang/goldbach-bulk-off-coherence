import Mathlib

namespace BOC.Isolated
open Finset

theorem tilt {p : ℝ} (hp : 3 < p) :
    p / (p-1) * (1-3/(2*p)) = (p-3/2)/(p-1) ∧
    1-3/p ≤ (1-3/(2*p))^2 := by
  have h : 0 < p := by linarith
  constructor
  · field_simp
  · field_simp
    nlinarith

theorem window {a b m r z : ℝ} (hb : 0 < b) (hz : 0 < z)
    (h : a*z ≤ (a/4)*z + (b*z)*m + r)
    (hr : r ≤ (a/4)*z) : a/(2*b) ≤ m := by
  apply (div_le_iff₀ (by positivity : 0 < 2*b)).mpr
  apply le_of_mul_le_mul_right _ hz
  nlinarith

theorem isolated {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    (s.card : ℝ) ≤ (s.filter (fun i => d i = 0)).card + ∑ i ∈ s, (d i : ℝ) := by
  have h : (∑ _i ∈ s, (1 : ℝ)) ≤
      ∑ i ∈ s, ((if d i = 0 then (1 : ℝ) else 0) + (d i : ℝ)) := by
    refine sum_le_sum fun i _ => ?_
    split
    · simp_all
    · simpa using (show (1 : ℝ) ≤ d i by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ‹d i ≠ 0›)
  simpa only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using h

theorem separated {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {t c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, c ≤ |a i - t*b i|) :
    (s.card : ℝ) * c^2 ≤ ∑ i ∈ s, (a i - t*b i)^2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  simpa using pow_le_pow_left₀ hc (h i hi) 2

end BOC.Isolated
#print axioms BOC.Isolated.tilt
#print axioms BOC.Isolated.window
#print axioms BOC.Isolated.isolated
#print axioms BOC.Isolated.separated
