import Mathlib
namespace BOC.HeightManakin
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem row (y d P : ℕ) :
    (∑ t ∈ ((y/d).divisors.filter fun t => P < t), ArithmeticFunction.vonMangoldt t) =
      Real.log (y/d : ℕ) - ∑ t ∈ ((y/d).divisors.filter fun t => t ≤ P), ArithmeticFunction.vonMangoldt t := by
  have h := sum_filter_add_sum_filter_not (y/d).divisors (fun t => P < t)
    (fun t => ArithmeticFunction.vonMangoldt t)
  simp only [not_lt, vonMangoldt_sum] at h
  exact eq_sub_of_add_eq h

theorem nested {y d t : ℕ} (h : d ∣ y) : t ∣ y / d ↔ d*t ∣ y := by
  rw [Nat.dvd_div_iff_mul_dvd h, mul_comm]

theorem correction (p : ℝ) (hp : 1 < p) :
    p/(p-1)^2 - 1/(p-1) = 1/(p-1)^2 := by
  have u : 0 < p-1 := by linarith
  field_simp
  ring

theorem ordinary (p : ℝ) (hp : 2 < p) :
    (1/(p-2))/(p+1/(p-2)) = 1/(p-1)^2 := by
  have u : 0 < p-2 := by linarith
  have z : 0 < p-1 := by linarith
  have e : 0 < p+1/(p-2) := by positivity
  field_simp
  ring

theorem derivative (a b c d : ℝ) :
    (a*b)*(c+d) = a*c*b + a*(b*d) := by ring

theorem collapse {a D : ℕ} (h : a ≤ D) :
    ∑ d ∈ (a.divisors.filter fun d => d ≤ D), μ d =
      if a = 1 then (1:ℤ) else 0 := by
  have e : (a.divisors.filter fun d => d ≤ D) = a.divisors := by
    exact filter_true_of_mem fun d hd => (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans h
  rw [e, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

theorem contract (A D : Finset ℕ) (w F : ℕ → ℝ) :
    (∑ d ∈ D, w d * ∑ a ∈ A with d ∣ a, F a) =
      ∑ a ∈ A, (∑ d ∈ D with d ∣ a, w d) * F a := by
  simp only [sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_comm]

theorem transfer (a b c d : ℝ) (h : a+b=c+d) : a-c=d-b := by linarith

#print axioms row
#print axioms nested
#print axioms correction
#print axioms ordinary
#print axioms derivative
#print axioms collapse
#print axioms contract
#print axioms transfer
end BOC.HeightManakin
