import Mathlib

namespace BOC.RoughPrefix
open Finset

theorem tied (p m : ℕ) (a b : ℝ) :
    (if p < m then a else 0) + ((if p ≤ m then b else 0) -
    (if p < m then b else 0)) =
    if p < m then a else if p = m then b else 0 := by
  rcases lt_trichotomy p m with h | h | h
  · simp [h, h.le]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

theorem sieve {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (u^2+r^2)*(v^2+r^2)*u^2*v^2 ≤
    (u^2*v^2+r*u*v^2+r*v*u^2+r^2*u*v)^2 := by
  have h1 : u^2+r^2 ≤ (u+r)^2 := by nlinarith
  have h2 : v^2+r^2 ≤ (v+r)^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) (sq_nonneg u)) (sq_nonneg v)).trans ?_
  exact le_of_eq (by ring)

theorem layers {ι : Type*} (s : Finset ι) (f e : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) :
    |∑ i ∈ s, f i * e i| ≤ ∑ i ∈ s, |e i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf i hi)

theorem center (a b p q : ℝ) :
    a*b-p*q = (a-p)*(b-q)+q*(a-p)+p*(b-q) := by ring

theorem projected {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (p q : ℝ) :
    ∑ i ∈ s, (a i*b i-p*q) = (∑ i ∈ s, (a i-p)*(b i-q)) +
      q * ∑ i ∈ s, (a i-p) + p * ∑ i ∈ s, (b i-q) := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => center _ _ _ _

theorem error {a b p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |q*a+p*b| ≤ |a|+|b| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hq
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hp

end BOC.RoughPrefix
#print axioms BOC.RoughPrefix.tied
#print axioms BOC.RoughPrefix.sieve
#print axioms BOC.RoughPrefix.layers
#print axioms BOC.RoughPrefix.center
#print axioms BOC.RoughPrefix.projected
#print axioms BOC.RoughPrefix.error
