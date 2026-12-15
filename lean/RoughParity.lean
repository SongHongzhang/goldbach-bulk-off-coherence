import Mathlib

namespace BOC.RoughParity
open Finset

theorem masses (evenMass oddMass primeMass : ℝ) :
    oddMass - primeMass =
    ((evenMass+oddMass)-(evenMass-oddMass))/2 - primeMass := by ring

theorem norm (m g : ℝ) (hm : m ≠ 0) (hg : g ≠ 0) :
    m*((1/m)^2+(1-1/m)^2/g) = 1/m+(1-1/m)^2/(g/m) := by
  field_simp

theorem expansion {r : ℝ} (hr : 1-2*r ≠ 0) :
    1/(1-2*r)-1 = 2*r+4*r^2/(1-2*r) := by
  field_simp
  ring

theorem ceiling {r : ℝ} (h : r ≤ 1/4) :
    4*r^2/(1-2*r) ≤ 8*r^2 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-2*r)]
  nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-4*r by linarith)]

theorem twist (t a p : ℝ) (hp : p^2=p) (ht : t*p = -p) (ha : a*p=p) :
    t*(a-p)^2=t*a^2+p := by
  calc
    _ = t*a^2 - 2*t*(a*p) + t*p^2 := by ring
    _ = _ := by rw [ha, hp, show 2*t*p = 2*(t*p) by ring, ht]; ring

theorem discard (x y a b : ℝ) :
    x*y-a*b = (x-a)*y + a*(y-b) := by ring

theorem scale {v k : ℝ} (hk : 1 ≤ k) (hv : k^2 ≤ v) :
    k ≤ v / Real.sqrt k := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by linarith))]
  have h : Real.sqrt k ≤ k := by
    nlinarith [Real.sq_sqrt (show 0 ≤ k by linarith)]
  nlinarith

end BOC.RoughParity
#print axioms BOC.RoughParity.masses
#print axioms BOC.RoughParity.norm
#print axioms BOC.RoughParity.expansion
#print axioms BOC.RoughParity.ceiling
#print axioms BOC.RoughParity.twist
#print axioms BOC.RoughParity.discard
#print axioms BOC.RoughParity.scale
