import Mathlib

namespace BOC.HeightTrace

open Finset
open scoped ComplexConjugate

theorem oddTrace (z : ℂ) (m : ℕ) (h : (z^2)^m = 1) (hz : z^2 ≠ 1) :
    ∑ j ∈ range m, z^(2*j+1) = 0 := by
  simp_rw [pow_add, pow_one, pow_mul, ← sum_mul]
  have ht := geom_sum_mul (z^2) m
  rw [h, sub_self] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hz), zero_mul]

theorem realPair (z v : ℂ) :
    2*z.re*v.re = (z*v).re + (z*conj v).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem select {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (i : ι) (w : ι → ℝ) (hw : ∀ j, w j = if j=i then 1/2 else 0) :
    ∑ j, a j * w j = a i / 2 := by
  simp [hw, mul_ite, div_eq_mul_inv]

theorem exposure (p x u v : ℕ) (hx : ¬ p ∣ x)
    (h : p*u+p*v=x) : False := by
  apply hx
  exact h ▸ dvd_add (dvd_mul_right p u) (dvd_mul_right p v)

theorem cost (g u v : ℝ) :
    (1/(g*u*v))^2 = 1/(g^2*u^2*v^2) := by
  rw [div_pow, one_pow, mul_pow, mul_pow]

theorem fieldGap (q d p : ℕ) (hq : d*p^2 < q) (hp : 1 < p) (hd : 1 ≤ d) :
    1 < d*p^2 ∧ d*p^2 < q :=
  ⟨by nlinarith [Nat.mul_le_mul_right (p^2) hd], hq⟩

theorem witness (r c t : ℝ) (hc : 0 ≤ c) (ht : 0 < t) :
    r*c ≤ t*c + (if t < r then r*c else 0) := by
  split
  · linarith [mul_nonneg ht.le hc]
  · rw [add_zero]; exact mul_le_mul_of_nonneg_right (by linarith) hc

theorem density (s x y c : ℝ) (hs : 0 < s) (hx : s ≤ x)
    (h : x^2 ≤ y*c) (hc : 0 < c) : s^2/c ≤ y := by
  rw [div_le_iff₀ hc]
  exact (pow_le_pow_left₀ hs.le hx 2).trans h

theorem remove (x y c : ℝ) (hx : |x-y| ≤ c) (hy : y ≤ -1/3000)
    (hc : c ≤ 1/6000) : x < 0 := by
  linarith [le_abs_self (x-y)]

#print axioms oddTrace
#print axioms realPair
#print axioms select
#print axioms exposure
#print axioms cost
#print axioms fieldGap
#print axioms witness
#print axioms density
#print axioms remove

end BOC.HeightTrace
