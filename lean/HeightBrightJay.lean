import Mathlib

namespace BOC.HeightBrightJay

open Finset

theorem powers {F : Type} [Field F] {d : ℕ} (x c : Fin d → F)
    (h : Function.Injective x)
    (g : ∀ j : Fin d, ∑ i, c i*x i^(j.val) = 0) : c = 0 :=
  Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero h g

theorem separate (a b k p : ℕ) (ha : k < a) (hp : 2 ≤ p)
    (hb : b < a+k) : b ≠ a*p := by
  have g := Nat.mul_le_mul_left a hp
  omega

theorem successive (a k p : ℕ) (hp : 2 ≤ p)
    (h : p^k = a) : a+a ≤ p^(k+1) := by
  rw [pow_succ,h]
  nlinarith

theorem selector (p u v : ℤ) (h : p^2 ∣ u-v+p) (hu : p ∣ u)
    (hv : p ∣ v) (hp : p ≠ 0) : p ∣ (u/p-v/p+1) := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  rw [Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp]
  obtain ⟨z,hz⟩ := h
  refine ⟨z, mul_left_cancel₀ hp ?_⟩
  linear_combination hz

theorem triangular (a j : ℕ) (ha : 1 ≤ a) :
    a * (a-1).choose j = (j+1)*a.choose (j+1) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simpa [Nat.succ_eq_add_one, mul_comm] using Nat.add_one_mul_choose_eq b j

theorem integralAt (g u : ℤ) (p : ℕ → ℤ) (k : ℕ) (h : g ∣ u) :
    g ∣ u*p k := dvd_mul_of_dvd_left h _

theorem outside (S : Finset ℤ) (y : ℤ) (hy : y ≠ 0) (hs : y ∉ S) :
    y * ∏ u ∈ S, (y-u) ≠ 0 := by
  refine mul_ne_zero hy (prod_ne_zero_iff.mpr ?_)
  intro u hu
  exact sub_ne_zero.mpr (by rintro rfl; contradiction)

#print axioms powers
#print axioms separate
#print axioms successive
#print axioms selector
#print axioms triangular
#print axioms integralAt
#print axioms outside

end BOC.HeightBrightJay
