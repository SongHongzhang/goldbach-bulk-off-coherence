import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightStepRank

theorem cover {ι : Type} (S : Finset ι) (a : ι → ℕ) (u d : ℕ)
    (h : u ≤ ∑ i ∈ S, a i) (ha : ∀ i ∈ S, a i ≤ d) :
    u ≤ S.card*d := by
  have h' : (∑ i ∈ S, a i) ≤ ∑ _i ∈ S, d := by
    exact Finset.sum_le_sum ha
  simpa using h.trans h'

theorem defect (D h f : ℕ) (hb : D ≤ f+h) (hh : 2*h ≤ D) :
    D ≤ 2*f := by omega

theorem degreeBudget (D a r b : ℕ) (hd : D ≤ a+r+b) :
    D-(r+b) ≤ a := by omega

theorem lift (p x y z : ℤ) (hp : p ≠ 0) (h : p*x=p^2*y+p*z) : x=p*y+z := by
  apply mul_left_cancel₀ hp
  rw [h]
  ring

theorem rankLoss (w m t r : ℝ) :
    w*m-(m-r)*(1-t) = (w-1)*m+r+(m-r)*t := by ring

theorem rankDelta (r m t : ℝ) :
    (m-r)*(1-t)-(m-(r+1))*(1-t)=1-t := by ring

theorem tail (x y t : ℝ) (h : x-y=t) (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (ht : 0 ≤ t) :
    t ≤ 2*t*x ∧ t ≤ 2*t*y ∧ y ≤ x := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem normCut (D B H : ℝ) (hd : 0 < D) (hh : 0 < H)
    (hb : 10*B ≤ D) : (D-B)*(3*H/5) > D*H/2 := by
  nlinarith [mul_le_mul_of_nonneg_right hb hh.le, mul_pos hd hh]

theorem twoAtFour {R : Type} [CommRing R] (x : R) (hx : x^2 = -1) : x^4=1 := by
  rw [show (4:ℕ)=2*2 by rfl, pow_mul, hx]
  ring

#print axioms cover
#print axioms defect
#print axioms degreeBudget
#print axioms lift
#print axioms rankLoss
#print axioms rankDelta
#print axioms tail
#print axioms normCut
#print axioms twoAtFour

end BOC.HeightStepRank
