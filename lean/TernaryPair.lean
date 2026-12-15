import Mathlib

namespace BOC.TernaryPair
open Finset

theorem modSign (j : ℕ) : (2 : ZMod 3)^j = (-1 : ZMod 3)^j := by
  rw [show (2 : ZMod 3) = -1 by decide]

theorem join (i j : ℕ) :
    (2 : ZMod 3)^i * 2^j = (-1 : ZMod 3)^(i+j+2) := by
  rw [← pow_add, modSign, pow_add _ (i+j)]
  norm_num

theorem test (u s : ZMod 3) (hu : u ≠ 0) (hs : s ≠ 0) :
    (u+s ≠ 0) ↔ u=s := by
  revert u s
  decide

theorem signed (u s : ℝ) (hu : u = 1 ∨ u = -1) (hs : s = 1 ∨ s = -1) :
    2*(if u=s then (1:ℝ) else 0)-1=s*u := by
  rcases hu with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num

theorem readout (k n : ℝ) :
    3*(k+(n-k)/3)-2*n=2*k-n := by ring

theorem symm (a b p q : ℝ) :
    (a-2*p)*(b-2*q)=a*b-2*a*q-2*p*b+4*p*q := by ring

theorem deduct (r s : ℝ) : (4*s-2*(2*s)-2*(2*s)+4*r)/4=r-s := by ring

theorem recover {ι : Type*} (rows : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ rows, 2*a i-1=b i) :
    2*(∑ i ∈ rows, a i)-(rows.card:ℝ) = ∑ i ∈ rows, b i := by
  rw [mul_sum, ← show ∑ _i ∈ rows, (1:ℝ) = rows.card by simp, ← sum_sub_distrib]
  exact sum_congr rfl h

theorem threshold (l n a j d e : ℝ) (ha : 0 < a)
    (hj : j = d+(3*l-2*n)/a+e) (he : -1/1152 ≤ d+(3*l-2*n)/a+e) :
    (2*n+a*(-1/1152-d-e))/3 ≤ l ∧ -1/1152 ≤ j := by
  constructor
  · have ht : -1/1152-d-e ≤ (3*l-2*n)/a := by linarith
    have := (le_div_iff₀ ha).mp ht
    nlinarith
  · rw [hj]; exact he

theorem sufficient {l n a j d e t : ℝ} (ha : 0 < a)
    (hj : j = d+(3*l-2*n)/a+e) (he : -t ≤ e)
    (hl : (2*n+a*(-1/1152-d+t))/3 ≤ l) : -1/1152 ≤ j := by
  have h : -1/1152-d+t ≤ (3*l-2*n)/a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith
  linarith

end BOC.TernaryPair
#print axioms BOC.TernaryPair.modSign
#print axioms BOC.TernaryPair.join
#print axioms BOC.TernaryPair.test
#print axioms BOC.TernaryPair.signed
#print axioms BOC.TernaryPair.readout
#print axioms BOC.TernaryPair.symm
#print axioms BOC.TernaryPair.deduct
#print axioms BOC.TernaryPair.recover
#print axioms BOC.TernaryPair.threshold
#print axioms BOC.TernaryPair.sufficient
