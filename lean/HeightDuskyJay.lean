import Mathlib

namespace BOC.HeightDuskyJay

open Finset

theorem squareTransform {ι κ : Type} (D : Finset ι) (K : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (f : κ → ι → ℝ) :
    (∑ i ∈ D, ∑ j ∈ D, a i*a j*(∑ k ∈ K, b k*f k i*f k j)) =
    ∑ k ∈ K, b k*(∑ i ∈ D, a i*f k i)^2 := by
  simp only [mul_sum]
  calc
    _ = ∑ i ∈ D, ∑ k ∈ K, ∑ j ∈ D, a i*a j*(b k*f k i*f k j) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [pow_two, sum_mul]
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

theorem normalise {ι : Type} (K : Finset ι) (u w : ι → ℝ)
    (hw : ∀ k ∈ K, w k ≠ 0) (G : ℝ)
    (hG : ∑ k ∈ K, (u k)^2/w k = G) :
    ∑ k ∈ K, w k*(u k/(G*w k))^2 = 1/G := by
  calc
    _ = (∑ k ∈ K, (u k)^2/w k) / G^2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      rw [div_pow, mul_pow, ← mul_div_assoc]
      have h := hw i hi
      by_cases hg : G = 0
      · simp [hg]
      field_simp
    _ = _ := by rw [hG]; simp [pow_two]

theorem intervalWeight {ι : Type} (K : Finset ι) (t d : ι → ℝ)
    (T : ℝ) (ht : ∀ i ∈ K, t i ≤ T) (hd : ∀ i ∈ K, 0 ≤ d i) :
    ∑ i ∈ K, t i*d i ≤ T*∑ i ∈ K, d i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ht i hi) (hd i hi)

theorem affine (a b v w T : ℝ) (ha : 1 ≤ |a|)
    (hv : |a*v+b| ≤ T) (hw : |a*w+b| ≤ T) :
    |v-w| ≤ 2*T := by
  have h := abs_sub (a*v+b) (a*w+b)
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (v-w))]

theorem inversion {ι : Type} [DecidableEq ι] (K : Finset ι)
    (f g : ι → ι → ℝ) (z : ι → ℝ)
    (inv : ∀ i ∈ K, ∀ j ∈ K,
      ∑ k ∈ K, f i k*g k j = if i=j then 1 else 0)
    (i : ι) (hi : i ∈ K) :
    ∑ k ∈ K, f i k * (∑ j ∈ K, g k j*z j) = z i := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ K, (if i=j then 1 else 0)*z j := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_mul, inv i hi j hj]
    _ = _ := by simp [ite_mul, hi]

theorem loss {ι : Type} (K : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ K, 0 ≤ w i) (T : ℝ) :
    (∑ i ∈ K, w i * (v i-u i)) ≤
      ∑ i ∈ K, w i * (max 0 (T-u i) + max 0 (v i-T)) := by
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  linarith [le_max_right (0:ℝ) (T-u i), le_max_right (0:ℝ) (v i-T)]

#print axioms squareTransform
#print axioms normalise
#print axioms intervalWeight
#print axioms affine
#print axioms inversion
#print axioms loss

end BOC.HeightDuskyJay
