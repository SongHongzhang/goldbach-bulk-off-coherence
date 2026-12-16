import Mathlib

namespace BOC.HeightFinfoot
open Finset

theorem row (s : Finset ℕ) (b : ℕ → ℝ) (a : ℝ)
    (h : a + ∑ i ∈ s, b i = 0) :
    |a| ≤ ∑ i ∈ s, |b i| := by
  rw [show a = -(∑ i ∈ s, b i) by linarith, abs_neg]
  exact abs_sum_le_sum_abs _ _

theorem traffic (s t : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (z : ℕ → ℕ → ℝ)
    (h : ∀ x ∈ s, w x + ∑ v ∈ t, f x v = 0)
    (hc : ∀ v ∈ t, 0 ≤ c v)
    (hcap : ∀ x ∈ s, ∀ v ∈ t, |f x v| ≤ c v * z x v)
    (M : ℝ) (hm : ∀ v ∈ t, ∑ x ∈ s, z x v ≤ M) :
    ∑ x ∈ s, |w x| ≤ (∑ v ∈ t, c v)*M := by
  refine (sum_le_sum fun x hx => row t (f x) (w x) (h x hx)).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun v hv => ?_
  refine (sum_le_sum fun x hx => hcap x hx v hv).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hm v hv) (hc v hv)

theorem test (s : Finset ℕ) (a b u : ℕ → ℝ) (hu : ∀ i ∈ s, |u i| ≤ 1)
    (h : ∑ i ∈ s, u i*b i = 0) :
    (∑ i ∈ s, u i*a i) ≤ ∑ i ∈ s, |a i-b i| := by
  rw [← sub_zero (∑ i ∈ s, u i*a i), ← h, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu i hi)

theorem localLoss (p : ℝ) (h : 3 < p) :
    (1-3/p) ≤ (1-1/p)^3 := by
  have a : 0 < p := by linarith
  field_simp
  nlinarith

theorem localOne (p : ℝ) (h : 3 < p) :
    (1-2/p) ≤ (1-1/p)^2 := by
  have a : 0 < p := by linarith
  field_simp
  nlinarith

theorem localTwo (p : ℝ) (h : 3 < p) :
    (1-1/p) ≤ (1-1/p)^2*((p-1)/(p-2)) := by
  have a : 0 < p := by linarith
  have b : 0 < p-2 := by linarith
  field_simp
  nlinarith

theorem mixture (s : Finset ℕ) (c : ℕ → ℝ) (h : ∀ i ∈ s, 0 ≤ c i)
    (ht : ∑ i ∈ s, c i = 1) : 1 + ∑ i ∈ s, 2*|c i| = 3 := by
  have e : ∑ i ∈ s, |c i| = ∑ i ∈ s, c i :=
    sum_congr rfl fun i hi => abs_of_nonneg (h i hi)
  rw [← mul_sum, e, ht]
  norm_num

theorem direction (a b u v : ℝ) (d : a ≤ b+v) (h : u ≤ a-b) : u ≤ v := by
  linarith

#print axioms row
#print axioms traffic
#print axioms test
#print axioms localLoss
#print axioms localOne
#print axioms localTwo
#print axioms mixture
#print axioms direction

end BOC.HeightFinfoot
