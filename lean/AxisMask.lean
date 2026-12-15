import Mathlib

namespace BOC.AxisMask
open Finset

theorem nonnegative (x : ℝ) (hx : |x| ≤ 1) :
    0 ≤ 1+x ∧ 1+x ≤ 2 := by
  rw [abs_le] at hx
  constructor <;> linarith

theorem kill (s : Finset ℕ) (p b : ℕ → ℝ)
    (h : ∀ y ∈ s, p y ≠ 0 → b y = -1) :
    ∑ y ∈ s, (1+b y)*p y = 0 := by
  apply sum_eq_zero
  intro y hy
  by_cases h0 : p y = 0
  · simp [h0]
  · simp [h y hy h0]

theorem collision (r t d q u : ℤ) (h : IsCoprime d q)
    (hd : d ∣ r) (ht : d ∣ t) (hq : q ∣ r+u) (hv : q ∣ t+u) :
    d*q ∣ r-t := by
  apply h.mul_dvd (dvd_sub hd ht)
  simpa using dvd_sub hq hv

theorem split (d t q u : ℤ) (h : q ∣ d*t+u) (g : IsCoprime q u) :
    IsCoprime q t := by
  obtain ⟨a,b,hab⟩ := g
  obtain ⟨c,hc⟩ := h
  refine ⟨a+b*c,-b*d,?_⟩
  linear_combination hab - b*hc

theorem strip (a b x f : ℝ) (h : |f| ≤ 1) (hx : |x| ≤ a-b) :
    |f*x| ≤ a-b := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans hx

theorem major (s : Finset ℕ) (v : ℕ → ℝ) (m A : ℝ)
    (h : ∀ i ∈ s, |v i| ≤ m) (hm : 0 ≤ m) (hv : ∑ i ∈ s, |v i| ≤ A) :
    ∑ i ∈ s, (v i)^2 ≤ m*A := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hm)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

theorem flipped (s k r m a d : ℝ) (h : d = s-m)
    (h₁ : 0 ≤ r) (h₂ : a ≤ k) :
    d + (0-r) - (s-a) ≤ k-m := by linarith

end BOC.AxisMask
#print axioms BOC.AxisMask.nonnegative
#print axioms BOC.AxisMask.kill
#print axioms BOC.AxisMask.collision
#print axioms BOC.AxisMask.split
#print axioms BOC.AxisMask.strip
#print axioms BOC.AxisMask.major
#print axioms BOC.AxisMask.flipped
