import Mathlib
namespace BOC.HeightOystercatcher
open Finset

theorem annihilate {ι : Type*} (s : Finset ι) (w z : ι → ℂ)
    (l : ℕ) (a : ℕ → ℂ) (h : ∀ i ∈ s, ∑ j ∈ range (l+1), a j * (z i)^j = 0) :
    ∑ j ∈ range (l+1), a j * (∑ i ∈ s, w i * (z i)^j) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  simp_rw [mul_left_comm (a _) (w i), ← mul_sum]
  rw [h i hi, mul_zero]

theorem recurrence (l : ℕ) (f : ℕ → ℂ) (h : ∑ j ∈ range (l+1), f j = 0)
    (g : ‖f 0‖ = 1) : 1 ≤ ∑ i ∈ range l, ‖f (i+1)‖ := by
  rw [sum_range_succ'] at h
  have v : ∑ i ∈ range l, f (i+1) = - f 0 := eq_neg_of_add_eq_zero_left h
  have k := norm_sum_le (range l) (fun i => f (i+1))
  rw [v, norm_neg, g] at k
  exact k

theorem factorial (l j : ℕ) (h : j ≤ l) :
    (l.choose j:ℝ) * j.factorial * (l-j).factorial = l.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem scale (l j : ℕ) (h : j ≤ l) (x : ℝ) (hx : 0 < x) :
    (l.choose j:ℝ)*j.factorial/x^j = (l.factorial/x^l)*(x^(l-j)/(l-j).factorial) := by
  have hp : 0 < ((l-j).factorial:ℝ) := by positivity
  field_simp
  rw [← factorial l j h, show x^l=x^j*x^(l-j) by rw [← pow_add, Nat.add_sub_of_le h]]
  ring

theorem oneSide {ι : Type*} (s : Finset ι) (f : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖=1) (h : ∑ i ∈ s, f i = 0) (g : ∑ i ∈ s, z i = 0)
    (a : ℝ) (u : ∀ i ∈ s, f i ≤ a) :
    ‖∑ i ∈ s, (f i:ℂ)*z i‖ ≤ s.card * a := by
  have e : (∑ i ∈ s, ((a:ℂ)-f i)*z i) = -(∑ i ∈ s, (f i:ℂ)*z i) := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, g, mul_zero, zero_sub]
  have k := norm_sum_le s (fun i => ((a:ℂ)-f i)*z i)
  rw [e,norm_neg] at k
  refine k.trans ?_
  calc
    (∑ i ∈ s, ‖((a:ℂ)-f i)*z i‖) = ∑ i ∈ s, (a-f i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [norm_mul,hz i hi,mul_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (u i hi))]
    _ ≤ s.card * a := by simp [sum_sub_distrib,h]

theorem signal (u v e : ℝ) (h : 2*e ≤ v) (hu : |u-v| ≤ e) : v/2 ≤ u := by
  linarith [(abs_le.mp hu).1]

theorem bound (x y z : ℝ) (h : x ≤ y*z) (hz : 0 < z) : x/z ≤ y :=
  (div_le_iff₀ hz).mpr h

#print axioms annihilate
#print axioms recurrence
#print axioms factorial
#print axioms scale
#print axioms oneSide
#print axioms signal
#print axioms bound
end BOC.HeightOystercatcher
