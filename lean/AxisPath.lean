import Mathlib

namespace BOC.AxisPath
open Finset

theorem reflect (w y : ℤ) : w-(w-y)=y := by ring

theorem affine (w s a y : ℤ) :
    w-(s*y+a)=(-s)*y+(w-a) := by ring

theorem repeatForm (s a b x : ℤ) (h : s*x+a ≠ s*x+b) : a ≠ b := by
  intro h'
  exact h (by rw [h'])

theorem anchored (s a b x : ℤ) (h₁ : s*x+a=0) (h₂ : s*x+b=0) :
    a=b := by linarith

theorem transmit {α : Type*} (c : α → ℝ) (v : ℕ → α) (m : ℕ)
    (h : ∀ i < m, c (v (i+1)) = c (v i)) :
    c (v m) = c (v 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [h m (by omega), ih (fun i hi => h i (by omega))]

theorem smallTail (r : ℝ) (m : ℕ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    ∑ i ∈ range m, r^(i+1) ≤ m*r := by
  calc
    _ ≤ ∑ _i ∈ range m, r := by
      apply sum_le_sum
      intro i hi
      rw [pow_succ]
      exact mul_le_of_le_one_left hr (pow_le_one₀ hr hu)
    _ = _ := by simp

theorem cluster {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b) :
    ∑ i ∈ s, (a i)^2 ≤ b*∑ i ∈ s, a i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

theorem threshold (x c e : ℝ) (hc : 0 < c) (he : x ≤ e*c) :
    x/c ≤ e := (div_le_iff₀ hc).mpr he

end BOC.AxisPath
#print axioms BOC.AxisPath.reflect
#print axioms BOC.AxisPath.affine
#print axioms BOC.AxisPath.repeatForm
#print axioms BOC.AxisPath.anchored
#print axioms BOC.AxisPath.transmit
#print axioms BOC.AxisPath.smallTail
#print axioms BOC.AxisPath.cluster
#print axioms BOC.AxisPath.threshold
