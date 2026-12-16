import Mathlib

namespace BOC.HeightScore

open Finset

theorem orthogonal {ι : Type*} (s : Finset ι) (p l : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ u : ι → ℝ, (∑ i ∈ s, u i*l i)^2 ≤ A * ∑ i ∈ s, p i*(u i)^2) :
    ∑ i ∈ s, (l i)^2/p i ≤ A := by
  have e := h fun i => l i / p i
  have a : ∑ i ∈ s, l i / p i * l i = ∑ i ∈ s, (l i)^2/p i := by
    exact sum_congr rfl fun i _ => by ring
  have b : ∑ i ∈ s, p i * (l i/p i)^2 = ∑ i ∈ s, (l i)^2/p i := by
    apply sum_congr rfl
    intro i hi
    have hp' := hp i hi
    field_simp
  rw [a,b] at e
  by_contra! hg
  nlinarith

theorem best (a u : ℝ) (h : |u| ≤ 1) :
    u*a ≤ |a| := by
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_right h (abs_nonneg a)

theorem lower (x y : ℝ) :
    |x| - (if 0 < y then 1 else if y < 0 then -1 else (0:ℝ))*x ≤ 2*|x-y| := by
  have h1 := le_abs_self (x-y)
  have h2 := neg_le_abs (x-y)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    split_ifs <;> linarith
  · rw [abs_of_nonpos hx]
    split_ifs <;> linarith

theorem unit (x e : ℝ) (he : 0 < e) :
    |x| ≤ Real.sqrt (x^2+e^2) ∧ Real.sqrt (x^2+e^2) ≤ |x|+e := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    gcongr
    nlinarith
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [mul_nonneg (abs_nonneg x) he.le, sq_abs x]

theorem cancellation (a b c d x y : ℝ) (h : a-c=x-y) (g : b=d) :
    (a+b)-(c+d)=x-y := by linarith

theorem raw (x t : ℝ) (ht : 0 < t) (h : t ≤ |x|) :
    |x| ≤ x^2/t := by
  rw [le_div_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg x), sq_abs x]

theorem asymmetric (a b : ℝ) :
    ((a+b)/2)^2 + ((a-b)/2)^2 = (a^2+b^2)/2 := by ring

#print axioms orthogonal
#print axioms best
#print axioms lower
#print axioms unit
#print axioms cancellation
#print axioms raw
#print axioms asymmetric
end BOC.HeightScore
