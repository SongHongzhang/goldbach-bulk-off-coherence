import Mathlib

namespace BOC.AxisError

theorem entry (x y w a : ℤ) :
    x*a + a*y - w*a = (x+y-w)*a := by ring

theorem hit {x y w a : ℤ} (ha : a ≠ 0) :
    (x+y-w)*a = 0 ↔ x+y=w := by
  rw [mul_eq_zero, or_iff_left ha, sub_eq_zero]

theorem nonzero {α : Type*} [Fintype α] (d : α → ℝ) (h : ∀ i, 0 < d i) :
    (Fintype.card α : ℝ)^2 ≤ (∑ i, d i) * (∑ i, (d i)⁻¹) := by
  have g := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (d i))
    (fun i => (Real.sqrt (d i))⁻¹)
  have t (i) : Real.sqrt (d i) * (Real.sqrt (d i))⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (h i)))
  simpa only [t, inv_pow, Real.sq_sqrt (le_of_lt (h _)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] using g

theorem loss {m k e r : ℝ} (h : (m-k)^2 ≤ e*r) :
    m - Real.sqrt (e*r) ≤ k := by
  have a := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at a
  linarith [le_abs_self (m-k)]

theorem cauchy {a b d : ℚ} (h : a ≠ b) :
    a*(d/(a-b)) - (d/(a-b))*b = d := by
  field_simp [sub_ne_zero.mpr h]

theorem gain (p r t n : ℝ) :
    n*r + (n*p-t) - n*p = n*r-t := by ring

theorem support {k b r s d : ℝ} (h : k ≤ b+r-s) :
    d+k-b ≤ d+r-s := by linarith

theorem align (k b r u s t d e : ℝ) (h : k ≤ b+r-u)
    (g : t ≤ d+k-b-(s-e)) : t ≤ d+(r-s)-(u-e) := by linarith

#print axioms entry
#print axioms hit
#print axioms nonzero
#print axioms loss
#print axioms cauchy
#print axioms gain
#print axioms support
#print axioms align

end BOC.AxisError
