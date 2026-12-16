import Mathlib

namespace BOC.HeightMesh

open Finset
open scoped BigOperators

theorem product (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x+x⁻¹)*(y+y⁻¹)=x*y+(x*y)⁻¹+x/y+(x/y)⁻¹ := by
  field_simp
  ring

theorem gram {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → κ → ℝ) (w : ι → ℝ) (m : ℝ)
    (h : ∀ a b, ∑ i, A a i * A b i = if a=b then m else 0) :
    ∑ i, (∑ a, w a * A a i)^2 = m * ∑ a, (w a)^2 := by
  simp_rw [sq, sum_mul_sum]
  have e (i : κ) (a b : ι) : w a*A a i*(w b*A b i)=w a*w b*(A a i*A b i) := by ring
  simp_rw [e]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp_rw [← mul_sum,h]
  simp [mul_ite, mul_comm]

theorem bessel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → κ → ℝ) (b : κ → ℝ) (m : ℝ) (hm : 0 < m)
    (h : ∀ a c, ∑ i, A a i * A c i = if a=c then m else 0) :
    ∑ a, (∑ i, b i * A a i)^2 ≤ m * ∑ i, (b i)^2 := by
  let w := fun a => ∑ i, b i * A a i
  let t := fun i => ∑ a, w a * A a i
  have e : ∑ i, b i * t i = ∑ a, (w a)^2 := by
    unfold t
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sq]
    conv_rhs => rhs; change ∑ i, b i * A a i
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have g : ∑ i, (t i)^2 = m*∑ a, (w a)^2 := gram A w m h
  have l : 0 ≤ ∑ i, ((m^2)*(b i)^2 - (2*m)*(b i*t i)+(t i)^2) :=
    sum_nonneg fun i _ => by nlinarith [sq_nonneg (m*b i-t i)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,e,g] at l
  change ∑ a, (w a)^2 ≤ _
  apply le_of_mul_le_mul_left _ hm
  linarith

theorem project {F : Type*} [CommRing F] {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (A : ι → κ → F) (m t : F) (a c : ι) (h : a ≠ c)
    (g : ∀ x y, ∑ j, A x j * A y j = if x=y then m else 0) :
    ∑ j, (t*A a j) * A c j = 0 := by
  simp_rw [mul_assoc,← mul_sum,g,ite_eq_right h,mul_zero]

theorem gap (p s : ℝ) (hp : 0 < p) (h : p^2/2 ≤ 8*s) : 1/16 ≤ s/p^2 := by
  rw [le_div_iff₀ (by positivity)]; linarith

theorem tangent {F : Type*} [Field F] (x t z : F)
    (a : x^2+t*x+(2-z)*t^2=0) : (2*x+t)^2=(4*z-7)*t^2 := by
  linear_combination 4*a

theorem double {F : Type*} [Field F] (x t z : F) (ht : t ≠ 0)
    (a : x^2+t*x+(2-z)*t^2=0) (h : 2*x+t=0) : 4*z=7 := by
  have e := tangent x t z a
  rw [h,zero_pow (by decide : 2 ≠ 0)] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero 2 ht))

theorem indicator (m t x : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hm : m ≤ 1)
    (h : 0 < m → t ≤ x) : m*t ≤ x := by
  rcases le_or_gt m 0 with h₁|h₁
  · exact (mul_nonpos_of_nonpos_of_nonneg h₁ ht).trans hx
  · exact (mul_le_of_le_one_left ht hm).trans (h h₁)

#print axioms product
#print axioms gram
#print axioms bessel
#print axioms project
#print axioms gap
#print axioms tangent
#print axioms double
#print axioms indicator

end BOC.HeightMesh
