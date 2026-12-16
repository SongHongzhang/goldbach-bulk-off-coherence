import Mathlib

namespace BOC.HeightPigeon
open Finset

theorem low (d : ℕ) (h : 1 ≤ d) : 3*d ≤ d*d+2 := by
  by_cases h₁ : d ≤ 2
  · interval_cases d <;> decide
  nlinarith

theorem high (d : ℝ) : 4*d ≤ d*d+4 := by nlinarith [sq_nonneg (d-2)]

theorem bad (d : ℝ) (hd : 3 ≤ d) :
    3*(d^2-3*d+2) ≥ d ∧ 3*(d^2-4*d+4) ≥ d := by
  constructor <;> nlinarith [sq_nonneg (d-3)]

theorem sumRows (s : Finset ℕ) (w p b : ℕ → ℝ) (k c r : ℝ)
    (hc : 0 ≤ c) (hr : ∑ i ∈ s, p i ≤ r)
    (h : ∀ i ∈ s, k + b i/3 ≤ w i + c*p i) :
    s.card*k + (∑ i ∈ s, b i)/3 ≤ ∑ i ∈ s, w i + c*r := by
  have t := sum_le_sum h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div,
      sum_add_distrib, ← mul_sum] at t
  exact le_trans t (by gcongr)

theorem opt (n m : ℕ) (h : m ≤ n) :
    let t := min m (n-m)
    4*t+(n-m-t)+4*(m-t) = max (n+2*m) (4*m) := by
  dsimp
  omega

theorem lowAnchor (k : ℕ) (h : 2 ≤ k) : k ≤ 2*(k-1) := by omega

theorem lowCycle (k : ℕ) (h : 3 ≤ k) : k ≤ 3*(k-2) := by omega

theorem highCycle (k e : ℕ) (h : e ≤ k) (h' : 2 ≤ k)
    (hne : k ≠ 2 ∨ e ≠ 2) : k + 2*e ≤ 4*(k-1) + (4*(k-1)-2*e) := by omega

theorem pairBlock (a b c d : ℤ) (ha : a^2=1) (hb : b^2=1)
    (hc : c^2=1) (hd : d^2=1) (h : a*d-b*c ≠ 0) :
    (a*d-b*c)^2 = 4 ∧ a*c+b*d=0 := by
  have h₁ : (a*d)^2 = 1 := by rw [mul_pow, ha, hd, one_mul]
  have h₂ : (b*c)^2 = 1 := by rw [mul_pow, hb, hc, one_mul]
  have h₃ : (a*d-b*c)*(a*d+b*c) = 0 := by nlinarith
  have h₄ := (mul_eq_zero.mp h₃).resolve_left h
  constructor
  · nlinarith [sq_nonneg (a*d+b*c)]
  · have eq : a*c+b*d = (a*d+b*c)*c*d := by
      linear_combination -(a*c)*hd - (b*d)*hc
    rw [eq,h₄,zero_mul,zero_mul]

theorem repair (u t b e : ℕ) (h : b ≤ 3*e) (h' : t ≤ e+8*b)
    (hu : u ≤ 3*t) : b+u ≤ 78*e := by omega

#print axioms low
#print axioms high
#print axioms bad
#print axioms sumRows
#print axioms opt
#print axioms lowAnchor
#print axioms lowCycle
#print axioms highCycle
#print axioms pairBlock
#print axioms repair

end BOC.HeightPigeon
