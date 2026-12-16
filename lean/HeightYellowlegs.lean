import Mathlib

namespace BOC.HeightYellowlegs
open Finset

theorem localFactor (p : ℝ) (hp : 2 < p) :
    (p-2)/(p-1)*(1+1/(p-1)) = 1-1/(p-1)^2 := by
  have h : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem omission (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    1-a*b ≤ 1-a+(1-b) := by nlinarith

theorem common (n m d L K : ℝ) (hL : 0 < L) (hK : 0 < K)
    (hd : (L-K)*(m+d) ≤ (n-m)*K/2) :
    (n-m)/(2*L) ≤ (n+d)/L-(m+d)/K := by
  field_simp
  linarith

theorem tail (a x y t : ℝ) (h : a ≤ 1) (g : |x-y| ≤ t) :
    |x-y-a*(x-y)| ≤ (1-a)*t := by
  rw [show x-y-a*(x-y) = (1-a)*(x-y) by ring]
  rw [abs_mul]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_mul_of_nonneg_left g (sub_nonneg.mpr h)

theorem negative (p q a c : ℤ) (ha : 0 ≤ a) (h : 2*(a+c) < q-p) :
    2*(p-a+c) < p+q := by omega

theorem cost (n m u : ℤ) : 4*u+2*(n+2*m) = 2*n+4*(u+m) := by ring

theorem step (d e x : ℝ) (h : |d| ≤ e) : x-d ≤ x+e := by
  linarith [(abs_le.mp h).1]

#print axioms localFactor
#print axioms omission
#print axioms common
#print axioms tail
#print axioms negative
#print axioms cost
#print axioms step

end BOC.HeightYellowlegs
