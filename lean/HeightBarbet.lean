import Mathlib
namespace BOC.HeightBarbet
open Finset

theorem multilinear {ι : Type*} [DecidableEq ι] (d E : Finset ι) (a : ι → ℝ) :
    (∏ i ∈ d, if i ∈ E then -a i else a i) =
    (∏ i ∈ d, a i) * ∏ i ∈ d, (1 + (if i ∈ E then (-2:ℝ) else 0)) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split <;> ring

theorem expand {ι : Type*} [DecidableEq ι] (d : Finset ι) (b : ι → ℝ) :
    (∏ i ∈ d, (b i + 1)) = ∑ t ∈ d.powerset, ∏ i ∈ t, b i := by
  rw [prod_add]
  simp

theorem partialSum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (x : ℝ) (h : ∀ i ∈ s, |a i| ≤ x) :
    |∑ i ∈ s, a i| ≤ s.card*x := by
  have t := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at t
  exact (abs_sum_le_sum_abs _ _).trans t

theorem rare (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x-y| ≤ 2 := by
  linarith [abs_sub x y]

theorem linearScale (u h r M : ℝ) (hr : r ≠ 0) (hh : h ≠ 0)
    (ht : M = r*u/h) : M*(h/r)*u = u^2 := by
  rw [ht]
  field_simp

theorem quadraticScale (u h r M : ℝ) (hr : r ≠ 0) (hh : h ≠ 0)
    (ht : M = r*u/h) : M^2*h/r^2 = u^2/h := by
  rw [ht]
  field_simp

theorem fixedBit (a b : ℤ) (ha : a*a=1) (hb : b*b=1) :
    (a*b)*(a*b)=1 := by
  calc
    _ = (a*a)*(b*b) := by ring
    _ = 1 := by rw [ha,hb,mul_one]

theorem transfer (x y a b e : ℝ) (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) :
    |(x-y)-(a-b)| ≤ 2*e := by
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  constructor <;> linarith

#print axioms multilinear
#print axioms expand
#print axioms partialSum
#print axioms rare
#print axioms linearScale
#print axioms quadraticScale
#print axioms fixedBit
#print axioms transfer
end BOC.HeightBarbet
