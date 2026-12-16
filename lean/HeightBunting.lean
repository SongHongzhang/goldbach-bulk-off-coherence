import Mathlib
namespace BOC.HeightBunting

theorem localProduct (p : ℝ) (hp : 3 ≤ p) :
    (1-2/p)⁻¹ = (p/(p-1))^2 * (1+1/(p*(p-2))) := by
  have a : 0 < p := by linarith
  have b : 0 < p-1 := by linarith
  have c : 0 < p-2 := by linarith
  have d : 0 < 1-2/p := by
    rw [sub_pos, div_lt_iff₀ a]
    linarith
  field_simp
  ring

theorem collision (p : ℝ) (hp : 3 ≤ p) :
    (1-1/p)/(1-2/p) = (p-1)/(p-2) := by
  have a : 0 < p := by linarith
  have c : 0 < p-2 := by linarith
  have d : 0 < 1-2/p := by
    rw [sub_pos, div_lt_iff₀ a]
    linarith
  field_simp

theorem twoOrMore (k : ℕ) (hk : 2 ≤ k) : k ≤ k*(k-1) :=
  Nat.le_mul_of_pos_right k (by omega)

theorem thirdMoment {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ℝ)
    (h : ∀ i ∈ s, |x i| ≤ m) :
    ∑ i ∈ s, |x i|^3 ≤ m * ∑ i ∈ s, (x i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_succ', sq_abs]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

theorem normalCase (s δ b : ℝ) (hs : 0 < s)
    (hsδ : 10*δ < s) (ht : min (b/s) 1 / 10 ≤ δ/s) : b ≤ 10*δ := by
  have e : δ/s < 1/10 := (div_lt_iff₀ hs).mpr (by linarith)
  have f : b/s < 1 := by
    by_contra! he
    rw [min_eq_right he] at ht
    linarith
  rw [min_eq_left f.le] at ht
  field_simp at ht
  linarith

theorem varianceCase (s δ b : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (h : s ≤ 10*δ) (hb : b^2/2 ≤ s^2 + δ^2) : |b| ≤ 15*δ := by
  rw [abs_le]
  constructor <;> nlinarith

theorem target (a b m x : ℝ) (h : |m-a| ≤ x) (hn : 0 ≤ m) (hx : x ≤ b) :
    -b ≤ a := by
  have e := (abs_le.mp h).2
  linarith

#print axioms localProduct
#print axioms collision
#print axioms twoOrMore
#print axioms thirdMoment
#print axioms normalCase
#print axioms varianceCase
#print axioms target
end BOC.HeightBunting
