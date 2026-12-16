import Mathlib

namespace BOC.HeightLapwing

open Finset

theorem reducedZero {a b l r : ℕ} (hc : a.Coprime b) (h : l*a=r*b) : b ∣ l := by
  exact hc.symm.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_left b r : b ∣ l*a)

theorem tinyZero {x D L : ℕ} (hD : D < L) (hx : L*x ≤ D) : x=0 := by
  by_contra h
  have k : 1 ≤ x := by omega
  have := Nat.mul_le_mul_left L k
  omega

theorem homogeneous (u a b x y : ℤ) (n : ℕ) (g : ℤ)
    (ha : g ∣ a) (hb : g ∣ b) : u*g^n ∣ u*(x*a-y*b)^n := by
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
    (dvd_sub (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y)) n)

theorem tailBound (a : ℕ → ℝ) (s : Finset ℕ) (r : ℕ) (t : ℝ)
    (ht : 1 ≤ t) (ha : ∀ i ∈ s, 0 ≤ a i) :
    t^r * (∑ i ∈ s with r ≤ i, a i) ≤ ∑ i ∈ s, a i * t^i := by
  rw [Finset.mul_sum]
  have ht' : 0 ≤ t := by linarith
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => r ≤ i) s)
    (fun i hi _ => mul_nonneg (ha i hi) (pow_nonneg ht' _)))
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h,k⟩ := mem_filter.mp hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht k) (ha i h)

theorem tailPositive (a : ℕ → ℕ) (d r : ℕ) (h : 0 < a d) :
    0 < (∑ i ∈ range (d+1) with r ≤ i, a i) ↔ r ≤ d := by
  constructor
  · intro ht
    by_contra hr
    have he : (range (d+1)).filter (fun i => r ≤ i) = ∅ := by
      ext i
      simp only [mem_filter, mem_range, notMem_empty, iff_false]
      omega
    rw [he, sum_empty] at ht
    omega
  · intro hr
    exact h.trans_le (single_le_sum (f := a) (fun i _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self d),hr⟩))

theorem tailDivides (a : ℕ → ℕ) (s : Finset ℕ) (g : ℕ)
    (h : ∀ i ∈ s, g ∣ a i) : g ∣ ∑ i ∈ s, a i :=
  Finset.dvd_sum h

theorem tailWitness (g x : ℕ) (h : g ∣ x) (hx : 0 < x) : g ≤ x :=
  Nat.le_of_dvd hx h

theorem topDegree (N d c k : ℕ) (h : k ≤ N*d) :
    (N*c + (N*d-k) : ℕ) + k = N*d+N*c := by omega

#print axioms reducedZero
#print axioms tinyZero
#print axioms homogeneous
#print axioms tailBound
#print axioms tailPositive
#print axioms tailDivides
#print axioms tailWitness
#print axioms topDegree

end BOC.HeightLapwing
