import Mathlib

namespace BOC.HeightRill

open Finset

theorem cancellation {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (f : ι → ℂ)
    (z : ℂ) (hz : z ≠ 1) (h : ∀ i, f (σ i) = z * f i) :
    ∑ i, f i = 0 := by
  have e := Equiv.sum_comp σ f
  simp_rw [h, ← mul_sum] at e
  have a : (z-1) * (∑ i, f i) = 0 := by rw [sub_mul,one_mul, e,sub_self]
  exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr hz)

theorem units {F : Type*} [Field F] (a b x : F) (hb : b ≠ 0) :
    ∃! y : F, a*x + b*y = 0 := by
  refine ⟨-(a*x)/b, by field_simp; ring, ?_⟩
  intro y hy
  rw [eq_div_iff hb]
  linear_combination hy

theorem nonzero {F : Type*} [Field F] (a b x y : F) (ha : a ≠ 0)
    (hx : x ≠ 0) (h : a*x+b*y = 0) : y ≠ 0 := by
  rintro rfl
  rw [mul_zero, add_zero] at h
  exact mul_ne_zero ha hx h

theorem density (M a b u : ℝ) (hu : 0 < u) :
    M * u / (u^2 * a * b) = (M/u)/(a*b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, ← inv_pow]
  field_simp

theorem centered (x y m n e : ℝ) (h : |x-m| ≤ e) (g : |y-n| ≤ e) :
    |(x-y)-(m-n)| ≤ 2*e := by
  rw [show (x-y)-(m-n) = x-m-(y-n) by ring]
  linarith [abs_sub (x-m) (y-n)]

theorem obstruction {ι : Type*} [Fintype ι] (f x e : ι → ℝ) (δ U : ℝ)
    (h : ∀ i, x i ≤ f i - δ * e i + U) :
    ∑ i, x i ≤ (∑ i, f i) - δ * ∑ i, e i + Fintype.card ι * U := by
  simpa only [sum_add_distrib,sum_sub_distrib, mul_sum,sum_const,card_univ,nsmul_eq_mul]
    using sum_le_sum (s := univ) (fun i _ => h i)

#print axioms cancellation
#print axioms units
#print axioms nonzero
#print axioms density
#print axioms centered
#print axioms obstruction

end BOC.HeightRill
