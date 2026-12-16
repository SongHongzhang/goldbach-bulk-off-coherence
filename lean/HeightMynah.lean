import Mathlib

namespace BOC.HeightMynah
open Finset

theorem productSeries {R : Type*} [CommSemiring R] (s : Finset ℕ) (z : R) :
    (∑ i ∈ s, z^i)^2 = ∑ i ∈ s, ∑ j ∈ s, z^(i+j) := by
  simp only [sq, sum_mul, mul_sum, pow_add]
  rw [sum_comm]

theorem nonzeroGeom {F : Type*} [Field F] (z : F) (k : ℕ) (h : z^k ≠ 1) :
    (∑ i ∈ range k, z^(i+1)) ≠ 0 ∨ z = 0 := by
  by_cases hz : z = 0
  · exact Or.inr hz
  left
  simp only [pow_succ, ← sum_mul]
  refine mul_ne_zero (fun hh => ?_) hz
  have e := geom_sum_mul z k
  rw [hh, zero_mul] at e
  exact h (sub_eq_zero.mp e.symm)

theorem walshStep (a b c d : ℝ) :
    (a+b)*(c+d)+(a-b)*(c-d)=2*(a*c+b*d) := by ring

theorem orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (x : ι → ℝ) (m : ℝ)
    (hm : ∀ i j, ∑ k, A k i * A k j = if i = j then m else 0) :
    ∑ k, (∑ i, A k i * x i)^2 = m * ∑ i, (x i)^2 := by
  calc
    _ = ∑ k, ∑ i, ∑ j, (A k i * A k j) * (x i * x j) := by
      simp only [sq, sum_mul, mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = ∑ i, ∑ j, (∑ k, A k i * A k j) * (x i * x j) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [sum_comm]; simp only [sum_mul]
    _ = _ := by simp [hm, ite_mul, sq, mul_sum]

theorem merge (z w : ℂ) (a b m : ℝ)
    (hz : Complex.normSq z + a = m) (hw : Complex.normSq w + b = m) :
    Complex.normSq (z + w) + a + b = 2*m + 2*(z * star w).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im] at *
  linarith

theorem localRead (n r t : ℝ) : (n-r)+r*t=n-(1-t)*r := by ring

theorem lostPrime (p j : ℕ) (hj : 0 < j) (h : j < p) : ¬ p ∣ j :=
  fun e => (Nat.le_of_dvd hj e).not_gt h

theorem weighted (p : ℝ) (hp : 2 < p) :
    1+3/(p-1) ≤ (p/(p-1))^3 := by
  have h : 0 < p-1 := by linarith
  field_simp
  linarith

theorem rankin {ι : Type*} (s : Finset ι) (u f : ι → ℝ) (b : ℝ)
    (hb : 0 < b) (hf : ∀ i ∈ s, 0 ≤ f i) (hu : ∀ i ∈ s, b ≤ u i) :
    ∑ i ∈ s, f i ≤ (∑ i ∈ s, f i * u i) / b := by
  rw [le_div_iff₀ hb, sum_mul]
  exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left (hu i h) (hf i h)

#print axioms productSeries
#print axioms nonzeroGeom
#print axioms walshStep
#print axioms orthogonal
#print axioms merge
#print axioms localRead
#print axioms lostPrime
#print axioms weighted
#print axioms rankin
end BOC.HeightMynah
