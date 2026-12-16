import Mathlib

namespace BOC.AxisSat
open Finset

variable {M : Type*} [AddCommGroup M]

def layer (s : ℕ) (L : AddSubgroup M) : AddSubgroup M where
  carrier := {x | (2^s : ℕ) • x ∈ L}
  add_mem' := by
    intro x y hx hy
    change (2^s : ℕ) • (x+y) ∈ L
    rw [smul_add]
    exact L.add_mem hx hy
  zero_mem' := by change (2^s : ℕ) • (0:M) ∈ L; simp
  neg_mem' := by
    intro x hx
    change (2^s : ℕ) • (-x) ∈ L
    rw [smul_neg]
    exact L.neg_mem hx

theorem start (L : AddSubgroup M) : layer 0 L = L := by
  ext x
  change (2^0 : ℕ) • x ∈ L ↔ _
  simp

theorem iter (s t : ℕ) (L : AddSubgroup M) :
    layer s (layer t L) = layer (s+t) L := by
  ext x
  change (2^t : ℕ) • (2^s : ℕ) • x ∈ L ↔ (2^(s+t) : ℕ) • x ∈ L
  rw [← mul_smul, pow_add, mul_comm]

theorem row (x y z : M) (h : (2:ℕ) • x = (2:ℕ) • y + (2:ℕ) • z)
    (hi : Function.Injective (fun t : M => (2:ℕ) • t)) : x = y+z := by
  apply hi
  exact h.trans (smul_add _ _ _).symm

theorem coordinate (e s k : ℕ) : e ≤ s+k ↔ e-s ≤ k := by omega

theorem decrease (e s : ℕ) : (e-s)-1 = e-(s+1) := by omega

theorem readout (k j : ℕ) :
    (2*k)-(2*j+1) = (2*k)-min (2*k) (2*j+1) := by omega

theorem cost (x y d : ℝ) (ha : x ≥ d+y) (hb : y ≥ -1) :
    Real.exp (-x) ≤ Real.exp 1 * Real.exp (-d) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem scalarShift (q h p : ℝ) :
    (q+h) - (q+p) = h-p := by ring

#print axioms start
#print axioms iter
#print axioms row
#print axioms coordinate
#print axioms decrease
#print axioms readout
#print axioms cost
#print axioms scalarShift

end BOC.AxisSat
