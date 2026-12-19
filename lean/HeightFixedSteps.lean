import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq

namespace BOC.HeightFixedSteps

theorem twoOrbits (x y e : ℤ) (he : e^2=1) :
    (x+y)^2 + (e*x-e*y)^2 = x^2+y^2+(e*x)^2+(e*y)^2 := by
  linear_combination -2*x*y*he

theorem cost (I : Type) (S : Finset I) (x : I → ℤ) (q : ℤ)
    (h : ∀ i ∈ S, -q ≤ x i ∧ x i ≤ q) :
    (∑ i ∈ S, (x i)^2) ≤ S.card * q^2 := by
  have H : (∑ i ∈ S, (x i)^2) ≤ ∑ _i ∈ S, q^2 := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := h i hi
    nlinarith
  simpa using H

theorem signedSum (a b c : ℤ) :
    ((105*a-35)+(105*b+21))+(105*c-15)=105*(a+b+c)-29 := by ring

theorem noZero (t : ℤ) : 105*t-29 ≠ 0 := by omega

theorem fourFold (a b z : ℤ) :
    -(2*(a-b)-((a-b)+(b-a))) + z = -2*(a-b) + z := by ring

theorem vanish (e d : ℤ) (h : e^2=1) :
    -2*((1-e*e)*d)=0 := by rw [← sq, h]; ring

theorem survive (e d : ℤ) (h : e^2=1) :
    -2*((1-(-e)*e)*d)= -4*d := by
  rw [neg_mul e e, ← sq, h]; ring

theorem smallMod (p d : ℤ) (hd : d ≠ 0) (hl : -p < 4*d) (hr : 4*d < p) :
    ¬ p ∣ -4*d := by
  rintro ⟨a,ha⟩
  have hp : 0 < p := by omega
  rcases lt_trichotomy a 0 with h|h|h
  · have h' : a ≤ -1 := by omega
    nlinarith
  · subst a; simp at ha; omega
  · have h' : 1 ≤ a := by omega
    nlinarith

theorem augmentedRank (r m w : ℕ) (hw : w ≥ 1) (hr : r ≤ m) :
    (w-1)*m + r + (m-r) = w*m := by
  have h : w = w-1+1 := by omega
  calc
    _ = (w-1+1)*m := by rw [Nat.add_mul, one_mul]; omega
    _ = w*m := by rw [← h]

theorem priceDelta (m x : ℝ) :
    (m-(m-1)*(1-x)) - (m-m*(1-x)) = 1-x := by ring

#print axioms twoOrbits
#print axioms cost
#print axioms signedSum
#print axioms noZero
#print axioms fourFold
#print axioms vanish
#print axioms survive
#print axioms smallMod
#print axioms augmentedRank
#print axioms priceDelta

end BOC.HeightFixedSteps
