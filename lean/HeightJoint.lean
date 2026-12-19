import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightJoint

theorem jointParity {I V : Type} (A R : V → I → ℤ)
    (full : ∀ x y : I → ℤ, ∃ v, A v = x ∧ R v = y) (u w : I → ℤ) :
    (∃ v, ∀ i, A v i + R v i = u i ∧ A v i - R v i = w i) ↔
      ∀ i, 2 ∣ u i - w i := by
  constructor
  · rintro ⟨v,h⟩ i
    obtain ⟨h₁,h₂⟩ := h i
    exact ⟨R v i, by omega⟩
  · intro h
    obtain ⟨v,h₁,h₂⟩ := full (fun i => (u i + w i)/2) (fun i => (u i - w i)/2)
    refine ⟨v, fun i => ?_⟩
    simp only [h₁,h₂]
    have := h i
    omega

theorem smithPair (x y : ℤ) :
    (x+y, (x+y)-(x-y)) = (x+y, 2*y) := by
  congr 1
  ring

theorem fullDifference {I V : Type} (A B : V → I → ℤ)
    (full : ∀ x y : I → ℤ, ∃ v, A v = x ∧ B v = y) (x : I → ℤ) :
    ∃ v, ∀ i, A v i - B v i = x i := by
  obtain ⟨v,h,k⟩ := full x (fun _ => 0)
  exact ⟨v,by intro i; rw [h,k,sub_zero]⟩

theorem privateTest {I : Type} [DecidableEq I] (S : Finset I)
    (x b : I → ℤ) (i : I) (hi : i ∈ S)
    (hb : ∀ j ∈ S, j ≠ i → b j = 0) :
    ∑ j ∈ S, x j*b j = x i*b i := by
  apply Finset.sum_eq_single_of_mem i hi
  intro j hj h
  rw [hb j hj h,mul_zero]

theorem avoidZero (u v t : ℤ) (h : u ≠ v) :
    u-t ≠ 0 ∨ v-t ≠ 0 := by omega

theorem divisor (k d r : ℤ) (h : d-1 = (k+1)*r) :
    k*d+1 = (k+1)*(k*r+1) := by
  rw [show d = (k+1)*r+1 by omega]
  ring

theorem sieveBound (t : ℝ) :
    2*(8*(t+1)/64) - 3*t/4 ≤ 1/4-t/2 := by linarith

theorem flipped (x h u n : ℤ) : n-(x+h-u) = n-x-h+u := by ring

theorem normPair (x y : ℝ) : (x+y)^2 - (x-y)^2 = 4*x*y := by ring

#print axioms jointParity
#print axioms smithPair
#print axioms fullDifference
#print axioms privateTest
#print axioms avoidZero
#print axioms divisor
#print axioms sieveBound
#print axioms flipped
#print axioms normPair

end BOC.HeightJoint
