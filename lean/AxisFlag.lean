import Mathlib

namespace BOC.AxisFlag
open Finset

theorem fixed {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ a ∈ s, f a ≤ g a) (e : ∑ a ∈ s, f a = ∑ a ∈ s, g a) :
    ∀ a ∈ s, f a = g a := by
  intro a ha
  by_contra hn
  exact (sum_lt_sum h ⟨a,ha,lt_of_le_of_ne (h a ha) hn⟩).ne e

theorem support {i j k : ℕ} (a : i ≤ j) (b : j ≤ k) (c : k = i) :
    j = i := by omega

theorem weighted {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a b : ι → ℝ) (c : κ → ℝ) (u : ι → κ → ℝ)
    (hc : ∀ j ∈ t, 0 ≤ c j)
    (h : ∀ j ∈ t, ∑ i ∈ s, u i j * a i ≤ ∑ i ∈ s, u i j * b i) :
    ∑ i ∈ s, (∑ j ∈ t, c j * u i j) * a i ≤
    ∑ i ∈ s, (∑ j ∈ t, c j * u i j) * b i := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm, sum_comm (s := s)]
  exact sum_le_sum fun j hj => by
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (h j hj) (hc j hj)

theorem wordSize {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ s, b i ≠ 0) :
    (∏ i ∈ s, a i / b i) * (∏ i ∈ s, b i) = ∏ i ∈ s, a i := by
  rw [prod_div_distrib, div_mul_cancel₀ _ (prod_ne_zero_iff.mpr h)]

theorem rectangle (n b k d : ℕ) (h : d+b+1 = b*n*k)
    (u : ℕ) : (b+d)*u+u = b*n*k*u := by
  rw [← h]
  ring

theorem entropy (q w z : ℝ) (hw : 0 < w) (hz : 0 < z)
    (e : q = Real.sqrt w / z) :
    -q * Real.log (q/w) - q * Real.log q = 2*q*Real.log z := by
  have hq : 0 < q := by rw [e]; positivity
  have hsq : q ^ 2 = w / z^2 := by rw [e, div_pow, Real.sq_sqrt hw.le]
  rw [Real.log_div hq.ne' hw.ne']
  have h := congrArg Real.log hsq
  rw [Real.log_div hw.ne' (by positivity), Real.log_pow, Real.log_pow] at h
  norm_num at h
  linear_combination -q * h

theorem gap (l g p v h e : ℝ) (hl : 0 < l)
    (a : g-p ≤ l*v) (b : v ≤ h-e/2) :
    g-p ≤ l*h-l*e/2 := by nlinarith

end BOC.AxisFlag

#print axioms BOC.AxisFlag.fixed
#print axioms BOC.AxisFlag.support
#print axioms BOC.AxisFlag.weighted
#print axioms BOC.AxisFlag.wordSize
#print axioms BOC.AxisFlag.rectangle
#print axioms BOC.AxisFlag.entropy
#print axioms BOC.AxisFlag.gap
