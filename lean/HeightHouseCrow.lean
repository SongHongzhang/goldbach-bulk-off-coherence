import Mathlib

namespace BOC.HeightHouseCrow

theorem boundPrime (p a N : ℕ) (h : p*a ≤ N) (ha : N < a^3) : p < a^2 := by
  by_contra! he
  have ht := Nat.mul_le_mul_right a he
  rw [← pow_succ] at ht
  change a^3 ≤ p*a at ht
  omega

theorem divisorOrder (p q : ℕ) (hp : 1 < p) (h : q ∣ p-1) : q < p := by
  have := Nat.le_of_dvd (by omega : 0 < p-1) h
  omega

theorem samePlace (d q t : ℕ) (h : d=q) (k : d=t) : q=t := h.symm.trans k

theorem classify (a b c d : ℕ) (ha : a ≤ 1)
    (hc : c ≤ 1)
    (he : 2*a+3*b=2*c+3*d) : a=c ∧ b=d := by omega

theorem conflict (x y z s n : ℤ) (h : x+y=n) (g : x+z=n+s)
    (hs : s ≠ 0) : y ≠ z := by omega

theorem common (x y p n : ℕ) (hx : p ∣ x) (hy : p ∣ y) (h : x+y=n) :
    p ∣ n := h ▸ dvd_add hx hy

theorem minError (a b c d : ℕ) :
    min (a+c) (b+d) ≤ min a b + c + d := by omega

theorem unmatched (a b : ℕ) :
    (a-b)+(b-a)+2*min a b=a+b := by omega

theorem shiftDeficit (p m s c t : ℝ) (h : p=m+s-c) (hc : c ≤ t) :
    p-s+t ≥ m := by linarith

#print axioms boundPrime
#print axioms divisorOrder
#print axioms samePlace
#print axioms classify
#print axioms conflict
#print axioms common
#print axioms minError
#print axioms unmatched
#print axioms shiftDeficit

end BOC.HeightHouseCrow
