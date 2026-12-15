import Mathlib

namespace BOC.SignedLayer
open Finset

theorem slope (u t : ℝ) (h : 0 ≤ t) :
    |max (u-t) 0 - max u 0| ≤ t := by
  rw [abs_le]
  constructor <;> cases le_total 0 (u-t) <;> cases le_total 0 u <;>
    simp only [max_def] <;> split_ifs <;> linarith

theorem affine (x y : ℝ) :
    max (x-y) 0 = ((x-y)+|x-y|)/2 := by
  rcases le_total 0 (x-y) with h|h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

theorem deriv (u v t : ℂ) (r : ℕ) :
    (r:ℂ)*u^(r-1)*(Complex.I*t^2*v) =
    Complex.I*t^2*((r:ℂ)*u^(r-1)*v) := by ring

theorem endpoint (a b : ℝ) :
    2*Complex.I*((a:ℂ)/2+Complex.I*b/2) = Complex.I*a-b := by
  linear_combination (b:ℂ)*Complex.I_sq

theorem phase (a : ℝ) (j : ℕ) :
    ((Complex.I*a)^(2*j+1)).im = (-1:ℝ)^j*a^(2*j+1) := by
  rw [mul_pow, pow_succ Complex.I, pow_mul, Complex.I_sq]
  have h : (-1:ℂ)^j = (((-1:ℝ)^j : ℝ) : ℂ) := by simp
  rw [h, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem third (p : ℝ) : -2*((-1:ℝ)^1*p^2/6) = p^2/3 := by ring

theorem scale (a r : ℝ) (h : 1-2*r ≠ 0) :
    a/(1-2*r) - (1+2*r)*a = 4*r^2*a/(1-2*r) := by
  field_simp
  ring

theorem tail (s t u : ℝ) :
    (s - t) + u = s - (t - u) := by ring

end BOC.SignedLayer
#print axioms BOC.SignedLayer.slope
#print axioms BOC.SignedLayer.affine
#print axioms BOC.SignedLayer.deriv
#print axioms BOC.SignedLayer.endpoint
#print axioms BOC.SignedLayer.phase
#print axioms BOC.SignedLayer.third
#print axioms BOC.SignedLayer.scale
#print axioms BOC.SignedLayer.tail
