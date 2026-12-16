import Mathlib

namespace BOC.HeightSapsucker
open Finset

theorem translate (x y z v w : ℤ) (a : x+y=v) (b : z+y=w) :
    z = x+(w-v) := by omega

theorem noReturn (x v w : ℤ) (k : ℕ) (hk : 0 < k) (hv : v ≠ w) :
    x + k*(w-v) ≠ x := by
  have h : (k : ℤ) * (w-v) ≠ 0 := mul_ne_zero (by omega) (by omega)
  omega

theorem chain (e : ℕ) (he : 1 ≤ e) :
    e - (e+1)/2 = e/2 ∧ e/2 ≤ e-1 ∧ e-1 ≤ 2*(e/2) := by omega

theorem defect (s : Finset ℕ) (e : ℕ → ℕ) (h : ∀ i ∈ s, 1 ≤ e i) :
    2 * (∑ i ∈ s, e i / 2) ≥ ∑ i ∈ s, (e i - 1) ∧
    (∑ i ∈ s, e i / 2) ≤ ∑ i ∈ s, (e i - 1) := by
  rw [mul_sum]
  exact ⟨sum_le_sum fun i hi => (chain _ (h i hi)).2.2,
    sum_le_sum fun i hi => (chain _ (h i hi)).2.1⟩

theorem coprimeEnds (d : ℕ) : Nat.Coprime (2^d) (3^d) :=
  (show Nat.Coprime 2 3 by decide).pow_left d |>.pow_right d

theorem readOff (a b u v : ℤ) :
    (a+u)-(b+v) - (a-b) = u-v := by ring

theorem chainError (a b c r : ℤ) (h : a+b-r=c) :
    a-b-(r-2*b)=c := by omega

theorem lift (m k a b t e : ℤ) :
    (m*k*e-m*a-k*b+t) - (-m*a+t) - (-k*b+t) + t = m*k*e := by ring

theorem modThree (v w : ℤ) (hv : v%3 ≠ 0) (hw : w%3 ≠ 0)
    (hd : (v-w)%3 ≠ 0) (x : ℤ) :
    x%3 = 0 ∨ (v-x)%3 = 0 ∨ (w-x)%3 = 0 := by omega

#print axioms translate
#print axioms noReturn
#print axioms chain
#print axioms defect
#print axioms coprimeEnds
#print axioms readOff
#print axioms chainError
#print axioms lift
#print axioms modThree

end BOC.HeightSapsucker
