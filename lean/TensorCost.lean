import Mathlib

namespace BOC.TensorCost

open Finset

theorem tilt (l t : ℝ) (hl : l = 1 ∨ l = -1) (ht : |t| ≤ 2)
    (hs : l*t ≤ 0) : |l+t| ≤ 1 := by
  rw [abs_le] at ht ⊢
  rcases hl with h | h <;> subst l <;> constructor <;> linarith

theorem gain (p c e : ℝ) (hp : 1 - c ≤ p) (he : -c ≤ e) :
    1+c ≤ p + 3*c + e := by linarith

variable {ι κ : Type*}

theorem tensor (s : Finset ι) (d : Finset κ)
    (z : ι → ℝ) (u : κ → ι → ℝ) (a : κ → κ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, z x * z y *
      (∑ i ∈ d, ∑ j ∈ d, a i j * u i x * u j y)) =
    ∑ i ∈ d, ∑ j ∈ d, a i j * (∑ x ∈ s, z x * u i x) *
      (∑ y ∈ s, z y * u j y) := by
  simp only [mul_sum, sum_mul]
  calc
    _ = ∑ x ∈ s, ∑ i ∈ d, ∑ j ∈ d, ∑ y ∈ s,
          z x * z y * (a i j * u i x * u j y) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring

theorem test (s : Finset ι) (z : ι → ℝ) (A : ι → ι → ℝ)
    (hz : ∀ x ∈ s, |z x| ≤ 1) :
    (∑ x ∈ s, ∑ y ∈ s, z x * z y * A x y) ≤
      ∑ x ∈ s, ∑ y ∈ s, |A x y| := by
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
    (abs_nonneg _) (hz x hx)).trans (hz y hy))

theorem expand (r x y a b : ℝ) :
    (r*a+x)*(r*b+y) - r^2*a*b = r*a*y + r*b*x + x*y := by ring

theorem negative (s m g p : ℝ) (hg : 0 ≤ g) (h : (1+g)^2 ≤ m)
    (hs : s ≤ 1 + g) (hp : m = s + 2*p) : g/2 ≤ p := by nlinarith

theorem intervalGap (a c : ℝ)
    (h : 1+c ≤ |a-1|) : a ≤ -c ∨ 2+c ≤ a := by
  rcases le_abs.mp h with h | h
  · right; linarith
  · left; linarith

end BOC.TensorCost
#print axioms BOC.TensorCost.tilt
#print axioms BOC.TensorCost.gain
#print axioms BOC.TensorCost.tensor
#print axioms BOC.TensorCost.test
#print axioms BOC.TensorCost.expand
#print axioms BOC.TensorCost.negative
#print axioms BOC.TensorCost.intervalGap
