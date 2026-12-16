import Mathlib

namespace BOC.HeightSiskin

open Finset

theorem bit (x b : ℕ) (hx : x ≤ 1) (hb : b ≤ 1) (f : ℕ → ℚ)
    (h0 : f 0=1/4) (h1 : f 1=1/4) (h2 : f 2= -5/8) :
    (8/7)*(1/4-f (x+b))=x*b := by
  interval_cases x <;> interval_cases b <;> norm_num [h0, h1, h2]

theorem cosine (a b : ℝ) :
    Real.cos (a-b)-Real.cos (a+b)=2*Real.sin a*Real.sin b := by
  rw [Real.cos_sub, Real.cos_add]
  ring

theorem hyperbolic (a b : ℝ) :
    Real.cosh (a+b)-Real.cosh (a-b)=2*Real.sinh a*Real.sinh b := by
  rw [Real.cosh_add, Real.cosh_sub]
  ring

theorem selectSin (x : ℕ) (hx : x ≤ 1) (a : ℝ) :
    Real.sin (a*x)=x*Real.sin a := by interval_cases x <;> simp

theorem selectSinh (x : ℕ) (hx : x ≤ 1) (a : ℝ) :
    Real.sinh (a*x)=x*Real.sinh a := by interval_cases x <;> simp

theorem weights (a b : ℝ) (ha : 1 < a) (hb : b < 1) :
    0 < (1-b)/(a-b) ∧ (1-b)/(a-b) < 1 ∧
    (1-b)/(a-b)*a + (1-(1-b)/(a-b))*b=1 := by
  have h : 0 < a-b := by linarith
  refine ⟨div_pos (by linarith) h, (div_lt_one h).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem mixed (c k N B err : ℝ) (hc : c=0 ∨ c=1)
    (h0 : c=0 → |err| ≤ B*(k^2/N))
    (h1 : c=1 → |err| ≤ B*k) (hb : 0 ≤ B) (hn : 0 < N) :
    |err| ≤ B*(k^2/N+c*k) := by
  rcases hc with hc|hc
  · simpa [hc] using h0 hc
  · apply (h1 hc).trans
    apply mul_le_mul_of_nonneg_left _ hb
    rw [hc, one_mul]
    exact le_add_of_nonneg_left (by positivity)

theorem aggregate {ι : Type*} [Fintype ι] (g c k : ι → ℝ) (B N : ℝ)
    (h : ∀ i, |g i - (N*c i-k i)| ≤ B*(k i^2/N+c i*k i)) :
    |∑ i, g i - ∑ i, (N*c i-k i)| ≤ B*((∑ i, k i^2)/N+∑ i, c i*k i) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => h i)).trans_eq
  rw [← mul_sum, sum_add_distrib, ← sum_div]

#print axioms bit
#print axioms cosine
#print axioms hyperbolic
#print axioms selectSin
#print axioms selectSinh
#print axioms weights
#print axioms mixed
#print axioms aggregate

end BOC.HeightSiskin
