import Mathlib

namespace BOC.ArcNorm
open Finset

theorem overlap {ι : Type*} (s : Finset ι) (a f : ι → ℝ) {t c k : ℝ} {m : ℕ}
    (ht : 0 < t) (hc : 0 ≤ c) (ha : ∀ i ∈ s, |a i| ≤ c)
    (hk : ∑ i ∈ s, |f i|^m ≤ k) (h : c*k ≤ t^m) :
    ∑ i ∈ s, (if t ≤ |f i| then |a i| else 0) ≤ 1 := by
  apply le_of_mul_le_mul_left _ (pow_pos ht m)
  rw [mul_one, mul_sum]
  calc
    _ ≤ ∑ i ∈ s, c * |f i|^m := by
      refine sum_le_sum fun i hi => ?_
      split
      next hi' =>
        rw [mul_comm]
        exact mul_le_mul (ha i hi) (pow_le_pow_left₀ ht.le hi' _) (by positivity) hc
      next => rw [mul_zero]; positivity
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hk hc).trans h

theorem squareSieve {s a b c g h : ℝ} (hg : 0 < g) (hc : 0 ≤ c)
    (h₁ : g*s ≤ c*h*a) (h₂ : a ≤ 2*b) (hh : 0 ≤ h) :
    s ≤ 2*c*(h/g)*b := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hg]
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc hh)]

theorem fourth {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (b : ℝ)
    (hb : 0 < b) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * (x i)^2) ≤
      b * (∑ i ∈ s, a i * |x i|) + (∑ i ∈ s, a i * (x i)^4)/b^2 := by
  rw [mul_sum, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm, mul_div_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (ha i hi)
  rcases le_total |x i| b with h | h
  · have hu := mul_le_mul_of_nonneg_right h (abs_nonneg (x i))
    rw [← sq, sq_abs] at hu
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < b^2)]
    have h' := pow_le_pow_left₀ hb.le h 2
    rw [sq_abs] at h'
    nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg (x i))]

theorem split {p m d : ℝ} (h : 2*d ≤ p+m) (e : |p-m| ≤ d) :
    d/2 ≤ p ∧ d/2 ≤ m := by
  rw [abs_le] at e
  constructor <;> linarith

end BOC.ArcNorm
#print axioms BOC.ArcNorm.overlap
#print axioms BOC.ArcNorm.squareSieve
#print axioms BOC.ArcNorm.fourth
#print axioms BOC.ArcNorm.split
