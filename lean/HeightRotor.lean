import Mathlib

namespace BOC.HeightRotor

open Finset
open scoped ComplexConjugate

theorem pair (f : ℕ → ℂ) (h : ∀ a b, f (a*b) = f a * f b)
    (x y : ℕ) : f x * f y = f (x*y) := (h x y).symm

theorem four (t g u v : ℝ) (ht : 0 ≤ t) (hg : 0 ≤ g) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : t^4 < g^2*u*v) : t < g ∨ t < u ∨ t < v := by
  by_contra! a
  have b : g^2*u*v ≤ t^2*t*t := by gcongr <;> grind
  linarith [show t^2*t*t = t^4 by ring]

theorem period (n a b g : ℝ) (hn : a*b ≤ n) (hg : 1 ≤ g) (ha : 0 < a) (hb : 0 < b) :
    1+n*g/(a*b) ≤ 2*n*g/(a*b) := by
  have h : 0 ≤ n := (mul_pos ha hb).le.trans hn
  field_simp
  nlinarith

theorem split (g u v : ℝ) (hg : 0 < g) (hu : 0 < u) (hv : 0 < v) :
    g / (g*u*(g*v)) = 1/(g*u*v) := by field_simp

theorem roots {K : Type*} [Field K] (x y w : K)
    (h : x*(w-x) = y*(w-y)) : x=y ∨ x=w-y := by
  have hv : (x-y)*(x-(w-y))=0 := by linear_combination -h
  simpa only [mul_eq_zero, sub_eq_zero] using hv

theorem mix {K : Type*} [Field K] (x y b : K) (hb : b ≠ 0) (h : b*x=b*y) :
    x=y := mul_left_cancel₀ hb h

theorem square {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → κ → ℂ) (a : κ → ℝ) (m : ℂ)
    (hw : ∀ u v, ∑ i, w i u * conj (w i v) = if u=v then m else 0) :
    ∑ i, (∑ u, w i u*(a u : ℂ)) * conj (∑ v, w i v*(a v : ℂ)) =
      m * ∑ u, (a u : ℂ)^2 := by
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
  have h (i : ι) (u v : κ) : w i u * (a u : ℂ) * (conj (w i v) * (a v : ℂ)) =
      w i u * conj (w i v) * ((a u : ℂ) * (a v : ℂ)) := by ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp_rw [← sum_mul, hw]
  simp [ite_mul, sq]

theorem energy {κ : Type*} [Fintype κ] (a : κ → ℝ) (b t : ℝ) (hb : 0 ≤ b)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b) (ht : ∑ i, a i ≤ t) : ∑ i, (a i)^2 ≤ b*t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hb)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (ha i).2 (ha i).1

theorem bad (f g : ℝ) (hf : f ≤ -1/3000) (he : |g-f| ≤ 1/6000) : g < 0 := by
  linarith [le_abs_self (g-f)]

#print axioms pair
#print axioms four
#print axioms period
#print axioms split
#print axioms roots
#print axioms mix
#print axioms square
#print axioms energy
#print axioms bad

end BOC.HeightRotor
