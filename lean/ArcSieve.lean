import Mathlib

open Finset

namespace BOC.ArcSieve

/-- Multiplication by the prime is a permutation of the numerator group. -/
theorem rotate {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (p : G) (U : G → ℂ) :
    ∑ c : G, χ (c⁻¹) * U (c*p) = χ p * ∑ c : G, χ (c⁻¹) * U c := by
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun c => ?_
  change χ c⁻¹ * U (c*p) = χ p * (χ ((c*p)⁻¹) * U (c*p))
  rw [← mul_assoc, ← map_mul, mul_inv_rev, mul_inv_cancel_left]

theorem factor {G ι : Type*} [Group G] [Fintype G] (s : Finset ι)
    (χ : G →* ℂ) (p : ι → G) (a : ι → ℂ) (U : G → ℂ) :
    (∑ c : G, χ c⁻¹ * ∑ i ∈ s, a i * U (c*p i)) =
    (∑ i ∈ s, a i * χ (p i)) * ∑ c : G, χ c⁻¹ * U c := by
  rw [sum_mul]
  conv_lhs =>
    enter [2, c]
    rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← rotate χ (p i) U, mul_sum]
  exact sum_congr rfl fun c _ => by ring

/-- A bound at each modulus on one side, a single global bound on the other. -/
theorem mixed {ι κ : Type*} (S : Finset ι) (T : ι → Finset κ)
    (w : ι → ℝ) (P U : ι → κ → ℝ) {A B : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (ha : 0 ≤ A)
    (hp : ∀ i ∈ S, ∑ j ∈ T i, P i j ^ 2 ≤ A)
    (hu : ∑ i ∈ S, w i * ∑ j ∈ T i, U i j ^ 2 ≤ B) :
    ∑ i ∈ S, w i * (∑ j ∈ T i, P i j * U i j)^2 ≤ A*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu ha)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm A]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  exact (sum_mul_sq_le_sq_mul_sq (T i) (P i) (U i)).trans
    (mul_le_mul_of_nonneg_right (hp i hi) (sum_nonneg fun j _ => sq_nonneg _))

theorem density {k g n : ℕ} (e : g = k.gcd n) :
    k / g * g = k := by
  rw [e, Nat.div_mul_cancel (Nat.gcd_dvd_left k n)]

theorem scale {Q T P U : ℝ} (hq : 1 ≤ Q) (ht : 1 ≤ T)
    (hp : Q^2*T ≤ P) (hu : Q^2*T ≤ U) :
    Q*T ≤ P ∧ Q^2*T ≤ U ∧ Q^3 ≤ P*U := by
  have hq' : 0 ≤ Q := by linarith
  have h : Q^2 ≤ Q^2*T := le_mul_of_one_le_right (sq_nonneg _) ht
  have e : Q ≤ Q^2 := by nlinarith
  refine ⟨(mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ T)).trans hp,hu,?_⟩
  rw [pow_succ]
  exact mul_le_mul (h.trans hp) (e.trans (h.trans hu)) hq' ((sq_nonneg _).trans (h.trans hp))

end BOC.ArcSieve

#print axioms BOC.ArcSieve.rotate
#print axioms BOC.ArcSieve.factor
#print axioms BOC.ArcSieve.mixed
#print axioms BOC.ArcSieve.density
#print axioms BOC.ArcSieve.scale
