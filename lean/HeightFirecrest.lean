import Mathlib

namespace BOC.HeightFirecrest
open Finset

theorem loss (x y r b : ℝ) (hr : 0 < r) (h : x ≤ y/r + b) :
    (x-b)*r ≤ y := by
  exact (le_div_iff₀ hr).mp (by linarith)

theorem subset (p : Finset ℕ) (k : ℕ) (h : k ≤ p.card) :
    1 ≤ (p.powersetCard k).card := by
  rw [card_powersetCard]
  exact Nat.choose_pos h

theorem counter (n m d k : ℕ) (h : m+d=n) (g : k ∣ m+2) :
    k ∣ n+2-d := by
  have a : n+2-d=m+2 := by omega
  rwa [a]

theorem nonzero (p m : ℕ) (hp : 2 < p) (h : p ∣ m+2) : ¬p ∣ m := by
  intro e
  have h' := (Nat.dvd_add_right e).mp h
  exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) h')

theorem reverseSign (p q a c : ℤ) (h : 2*(a+c) < p-q) (hc : 0 ≤ c) :
    2*(p-a+c) > p+q := by omega

theorem factorialRate (x y z t : ℝ) (h : x ≤ y-z) (h' : y ≤ t) :
    x ≤ t-z := by linarith

theorem reversal (s u v : ℝ) (hu : u ≤ 1+2*s)
    (hv : 1+3*s ≤ v) : s ≤ v-u := by linarith

#print axioms loss
#print axioms subset
#print axioms counter
#print axioms nonzero
#print axioms reverseSign
#print axioms factorialRate
#print axioms reversal

end BOC.HeightFirecrest
