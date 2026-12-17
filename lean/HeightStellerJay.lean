import Mathlib

namespace BOC.HeightStellerJay

theorem shift (n x j k t p d : ℤ) (h : n-x=p*t)
    (hp : d ∣ p-1) :
    d ∣ n-j-k ↔ d ∣ t+x-j-k := by
  have s : d ∣ (p-1)*t := dvd_mul_of_dvd_left hp t
  constructor
  · intro e
    convert dvd_sub e s using 1
    linear_combination -h
  · intro e
    convert dvd_add e s using 1
    linear_combination h

theorem witness (n x k p d : ℤ) (h : n-x=p*k) (hp : d ∣ p-1) :
    d ∣ n-x-k := by
  rw [h, show p*k-k=(p-1)*k by ring]
  exact dvd_mul_of_dvd_left hp k

theorem nonRoot (n x k p : ℤ) (e : n-x=p*k) (hp : 1 < p) (hk : k ≠ 0) :
    n-x-k ≠ 0 := by
  rw [e, show p*k-k=(p-1)*k by ring]
  exact mul_ne_zero (by omega) hk

theorem sameResidue (p t s : ℤ) :
    p-1 ∣ p*t-(t+2*s*(p-1)) := by
  use t-2*s
  ring

theorem onePrime (p t k : ℤ) (hp : p ≠ 0) (h : p*t=p*k) : t=k :=
  mul_left_cancel₀ hp h

theorem mass (g h q r : ℕ) (hg : g ∣ q) (hh : h ∣ r) :
    g*h ∣ q*r := mul_dvd_mul hg hh

theorem reciprocal (X p t : ℝ) (ht : 0 < t) (hp : 0 < p)
    (hx : p*t ≤ 2*X) : 1 ≤ (2*X/t)*(1/p) := by
  rw [← mul_div_assoc, le_div_iff₀ hp, one_mul, mul_one, le_div_iff₀ ht]
  exact hx

theorem cost (a H : ℝ) (h : H ≠ 0) : 1/H^2/H*(a*H)=a/H^2 := by
  field_simp

#print axioms shift
#print axioms witness
#print axioms nonRoot
#print axioms sameResidue
#print axioms onePrime
#print axioms mass
#print axioms reciprocal
#print axioms cost

end BOC.HeightStellerJay
