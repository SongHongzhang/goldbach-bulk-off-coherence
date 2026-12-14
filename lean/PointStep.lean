import Mathlib

noncomputable section
namespace BOC.PointStep
open Finset

theorem composite {q k : ℕ} (hq : 1 < q) (r : ℤ) (hr : r+1 < (k:ℤ)) :
    ¬ Nat.Prime ((q:ℤ)*k-q*r).toNat := by
  have ht : 1 < ((k:ℤ)-r).toNat := by omega
  have he : (q:ℤ)*k-q*r = ((q*((k:ℤ)-r).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ (k:ℤ)-r)]
    ring
  rw [he, Int.toNat_natCast]
  exact Nat.not_prime_mul hq.ne' ht.ne'

theorem vanish {q k : ℕ} (hq : 1 < q) (s : Finset ℤ)
    (hr : ∀ r ∈ s, r+1 < (k:ℤ)) (a u : ℤ → ℝ)
    (ha : ∀ i, ¬ Nat.Prime i.toNat → a i = 0) :
    (∑ r ∈ s, u r * a ((q:ℤ)*k-q*r)) = 0 := by
  apply sum_eq_zero
  intro r h
  rw [ha _ (composite hq r (hr r h)), mul_zero]

theorem upper (m k : ℕ) :
    (if m = 0 then 1 else 0 : ℤ) ≤
    ∑ j ∈ range (2*k+1), (-1 : ℤ)^j * (m.choose j : ℤ) := by
  cases m with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      simp
    · simp
  | succ m =>
    rw [Int.alternating_sum_range_choose_eq_choose, pow_mul]
    simp

theorem loss {ι : Type*} (s : Finset ι) (a v : ι → ℝ)
    (H : ℝ) (ha : ∀ i ∈ s, |a i| ≤ H) :
    |∑ i ∈ s, v i * a i|^2 ≤
      (∑ i ∈ s, v i ^ 2) * (s.card * H^2) := by
  rw [sq_abs]
  refine (sum_mul_sq_le_sq_mul_sq s v a).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← sq_abs (a i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2

theorem both {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a x y : V) :
    P (a-x) (a-y) - P a a = P x y - P x a - P a y := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

end BOC.PointStep
#print axioms BOC.PointStep.composite
#print axioms BOC.PointStep.vanish
#print axioms BOC.PointStep.upper
#print axioms BOC.PointStep.loss
#print axioms BOC.PointStep.both
