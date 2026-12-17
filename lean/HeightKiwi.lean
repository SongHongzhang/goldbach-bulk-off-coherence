import Mathlib

namespace BOC.HeightKiwi

open Finset

theorem shear (i t n : ℤ) :
    2*i*(n-t) = (i-t)^2 + 2*i*n - i^2 - t^2 := by ring

theorem row (b L k a j : ℤ) (hb : 2*L < b) (hl : 0 ≤ L)
    (hk : k-a ≤ 2*L) (hj : 1 ≤ j) : 1 ≤ a-k+b*j := by
  nlinarith

theorem degrees (m : ℚ) :
    2*(m*(m^2-1)/6) = m*(m^2-1)/3 := by ring

theorem makeUnit {R : Type} [CommRing R] (u t : R) (d : ℕ)
    (h : u^(d+1) + 1 + u*t = 0) : IsUnit u := by
  have e : u * (-(u^d+t)) = 1 := by
    rw [pow_succ] at h
    linear_combination -h
  exact ⟨⟨u, -(u^d+t), e, mul_comm _ _ |>.trans e⟩, rfl⟩

theorem factors {R : Type} [CommRing R] (u a c : R) (d : ℕ)
    (hu : IsUnit u) (h : u^d + a*c = 0) : IsUnit a := by
  have h1 : a*c = -(u^d) := by linear_combination h
  exact isUnit_of_mul_isUnit_left (h1.symm ▸ (hu.pow d).neg)

theorem small (v m d ε : ℝ) (hv : 0 < v)
    (hd : 0 < d) (h : v+m ≤ d*ε) : m/d ≤ ε := by
  rw [div_le_iff₀ hd]
  nlinarith

theorem readout (s a b : ℝ) :
    (s+a)-(s+b) = a-b := by ring

#print axioms shear
#print axioms row
#print axioms degrees
#print axioms makeUnit
#print axioms factors
#print axioms small
#print axioms readout

end BOC.HeightKiwi
