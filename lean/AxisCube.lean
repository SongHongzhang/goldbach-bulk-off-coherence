import Mathlib

namespace BOC.AxisCube

open Finset

theorem witness {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (a : ι → R) (h : ∑ i ∈ s, a i ≠ 0) :
    ∃ i ∈ s, a i ≠ 0 := by
  by_contra! g
  exact h (sum_eq_zero g)

theorem cover {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (f : ι → κ → ℝ) (c : ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ f i j)
    (hg : ∀ i ∈ s, ∃ j ∈ t, c*w i ≤ f i j) :
    c * ∑ i ∈ s, w i ≤ ∑ i ∈ s, ∑ j ∈ t, f i j := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨j,hj,h⟩ := hg i hi
  exact h.trans (single_le_sum (hf i hi) hj)

theorem dyadic {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (x c : R) (j t : ℕ) (h : (2:R)^j*c = 2^t*x) (hc : ¬ (2:R) ∣ c) :
    t ≤ j := by
  by_contra! g
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt g)
  rw [hk, pow_add, pow_succ, mul_assoc, mul_assoc] at h
  have e := mul_left_cancel₀ (pow_ne_zero j (two_ne_zero (α := R))) h
  exact hc ⟨_,e⟩

theorem price (D M : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (k j t : ℕ) (ht : t ≤ j) (hj : j ≤ k) :
    D^(k-j)*(min D (4*M))^j ≤ 4^t * (M^t*D^(k-t)) := by
  have e : k-t = k-j+(j-t) := by omega
  conv_lhs => rhs; rw [show j = t+(j-t) by omega, pow_add]
  have h : 0 ≤ min D (4*M) := by positivity
  calc
    _ ≤ D^(k-j)*((4*M)^t*D^(j-t)) := by
      gcongr
      · exact min_le_right _ _
      · exact min_le_left _ _
    _ = _ := by rw [e,pow_add, mul_pow]; ring

theorem total {ι : Type*} [Fintype ι] (π : ι ≃ ι) (c d : ι → ℝ)
    (h : ∀ i, c (π i) ≤ d i) :
    ∑ i, c i ≤ ∑ i, d i := by
  rw [← Equiv.sum_comp π c]
  exact sum_le_sum fun i _ => h i

theorem binomial (k : ℕ) (D M : ℝ) :
    (∑ j ∈ range (k+1), (min D (4*M))^j * D^(k-j) * (k.choose j : ℝ))
      = (min (2*D) (D+4*M))^k := by
  rw [← add_pow]
  congr 1
  rcases le_total D (4*M) with h|h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

theorem contribution (n t : ℕ) (w : Fin n → ℤ) (h : ∀ i, w i ≠ 0)
    (hd : ∀ i, (2:ℤ)^t ∣ w i) : (n:ℤ)*4^t ≤ ∑ i, w i ^ 2 := by
  have e : (n:ℤ)*4^t = ∑ _i : Fin n, (4:ℤ)^t := by simp
  rw [e]
  apply sum_le_sum
  intro i _
  obtain ⟨z,hz⟩ := hd i
  have hne : z ≠ 0 := fun hh => h i (by rw [hz,hh,mul_zero])
  have hsq : 1 ≤ z^2 := by
    rcases lt_or_gt_of_ne hne with g|g
    · nlinarith [show z ≤ -1 by omega]
    · nlinarith [show 1 ≤ z by omega]
  rw [hz,mul_pow,← pow_mul,mul_comm t, pow_mul]
  rw [show (2:ℤ)^2=4 by norm_num]
  exact le_mul_of_one_le_right (pow_nonneg (by norm_num : (0:ℤ) ≤ 4) t) hsq

end BOC.AxisCube
#print axioms BOC.AxisCube.witness
#print axioms BOC.AxisCube.cover
#print axioms BOC.AxisCube.dyadic
#print axioms BOC.AxisCube.price
#print axioms BOC.AxisCube.total
#print axioms BOC.AxisCube.binomial
#print axioms BOC.AxisCube.contribution
