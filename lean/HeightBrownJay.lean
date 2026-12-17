import Mathlib

namespace BOC.HeightBrownJay

theorem orbit (p d j y k : ℕ) (_hj : j ≤ d) (hp : 1 < p) (hy : k < y) :
    k < y*p^(d-j) := by
  have h : 0 < p^(d-j) := by positivity
  exact lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ h)

theorem rotate (p d j y k : ℕ) (hj : j ≤ d)
    (h : y ≡ k*p^j [MOD p^d-1]) (hpow : p^d ≡ 1 [MOD p^d-1]) :
    y*p^(d-j) ≡ k [MOD p^d-1] := by
  have u := h.mul_right (p^(d-j))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj] at u
  simpa using u.trans (hpow.mul_left k)

theorem shift (R : Type*) [CommRing R] (a : R) (i j : ℕ) :
    a^(i+j)=a^i*a^j := pow_add a i j

theorem gap (d N g : ℝ) (hd : 0 < d) (h : N ≤ 2*d*g) :
    N/(2*d) ≤ g := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem squareStep (Z t : ℤ) :
    (1+2*t*Z)^2 = 1+4*t*(Z+t*Z^2) := by ring

theorem atTwo (Z : ℤ) :
    (1+2*Z)^2=1+4*(Z+Z^2) := by ring

theorem orbitWeight (y k e r v : ℕ) (he : 1 ≤ e)
    (hy : y=k+e) (hr : r=k+1) (hv : v=min y r) :
    v-min k r=1 := by omega

theorem quotient (p : ℕ) (a : ℕ) (hp : 0 < p) :
    p^(a+1)/p^a=p := by
  rw [pow_succ, Nat.mul_div_cancel_left _ (by positivity)]

#print axioms orbit
#print axioms rotate
#print axioms shift
#print axioms gap
#print axioms squareStep
#print axioms atTwo
#print axioms orbitWeight
#print axioms quotient

end BOC.HeightBrownJay
