import Mathlib

namespace BOC.HeightSilverbill
open Finset

theorem half (u v e g : ℝ) (h₁ : 1-e ≤ u) (h₂ : v ≤ 1/2+g) :
    1/2-e-g ≤ u-v := by linarith

theorem comparison (n m a b d e : ℝ) (hm : 0 ≤ m) (h : |a-b| ≤ e)
    (hd : d=n*a-m*b) : |d-(n-m)*a| ≤ m*e := by
  rw [hd,show n*a-m*b-(n-m)*a = m*(a-b) by ring,abs_mul,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left h hm

theorem major (s t d k : ℝ) (hs : 0 < s) (ht : 1/3 ≤ t)
    (h : |d-s*t| ≤ s/12) (hk : k ≤ s/10) : 2*k < d := by
  nlinarith [(abs_le.mp h).1]

theorem high (p q a c : ℤ) (h : 2*(a+c) < p-q) (hc : 0 ≤ c) :
    p+q < 2*(p-a+c) := by omega

theorem addBlock (s : Finset ℕ) (m n : ℕ → ℤ)
    (h : ∀ i ∈ s, n i ≤ 2*m i) :
    ∑ i ∈ s, max (n i + 2*m i) (4*m i) = 4*∑ i ∈ s, m i := by
  rw [mul_sum]
  exact sum_congr rfl fun i hi => max_eq_right (by have := h i hi; omega)

theorem common (d e u v : ℤ) (h : d ≤ e+u) (h' : d ≤ e+v) :
    max (d-e) 0 ≤ min (max u 0) (max v 0) := by omega

theorem spread (x y k : ℝ) (h : k ≤ x+y) (hy : y ≤ k/2) :
    k/2 ≤ x := by linarith

#print axioms half
#print axioms comparison
#print axioms major
#print axioms high
#print axioms addBlock
#print axioms common
#print axioms spread

end BOC.HeightSilverbill
