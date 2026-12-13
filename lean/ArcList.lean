import Mathlib

open Finset

namespace BOC.ArcList

/-- Primitive conductors can be compared without knowing the ambient modulus. -/
theorem quotient {d e n : ℕ} (hd : 0 < d) (h : d ∣ e * n) :
    d / d.gcd e ∣ n := by
  have hg := Nat.gcd_pos_of_pos_left e hd
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← mul_assoc, mul_comm (d.gcd e) (d / _), mul_comm (d.gcd e) (e / _),
    Nat.div_mul_cancel (Nat.gcd_dvd_left d e), Nat.div_mul_cancel (Nat.gcd_dvd_right d e)]
  exact h

theorem paired {d e n : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : d ∣ e * n) (h' : e ∣ d * n) :
    (d / d.gcd e) * (e / d.gcd e) ∣ n := by
  apply (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left e hd)).mul_dvd_of_dvd_of_dvd
  · exact quotient hd h
  · rw [Nat.gcd_comm]
    exact quotient he h'

theorem descent {d k m : ℕ} (hd : 0 < d) (h : d ∣ k) :
    d / d.gcd m ∣ k / k.gcd m := by
  apply quotient hd
  apply dvd_trans h
  calc
    k = k.gcd m * (k / k.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)).symm
    _ ∣ m * (k / k.gcd m) := mul_dvd_mul_right (Nat.gcd_dvd_right k m) _

/-- The finite version of the low-frequency estimate, with the weights
    of the moduli absorbed into the second sequence. -/
theorem energy {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (P U : ι → κ → ℝ) (A : ℝ) (hp : ∀ i ∈ S, ∀ j ∈ T, |P i j| ≤ A) :
    ∑ i ∈ S, (∑ j ∈ T, P i j * U i j)^2 ≤
      (T.card : ℝ) * A^2 * ∑ i ∈ S, ∑ j ∈ T, U i j ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => (sum_mul_sq_le_sq_mul_sq T (P i) (U i)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun j _ => sq_nonneg _)
  simpa using sum_le_card_nsmul T (fun j => P i j ^ 2) (A^2)
    (fun j hj => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hp i hi j hj) 2)

theorem count {ι : Type*} (S : Finset ι) (f : ι → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (hf : ∀ i ∈ S, A ≤ |f i|) :
    (S.card : ℝ) * A^2 ≤ ∑ i ∈ S, f i ^ 2 := by
  have h : ∑ _i ∈ S, A^2 ≤ ∑ i ∈ S, f i ^ 2 :=
    sum_le_sum fun i hi => by simpa using pow_le_pow_left₀ ha (hf i hi) 2
  simpa using h

end BOC.ArcList

#print axioms BOC.ArcList.quotient
#print axioms BOC.ArcList.paired
#print axioms BOC.ArcList.descent
#print axioms BOC.ArcList.energy
#print axioms BOC.ArcList.count
