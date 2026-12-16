import Mathlib

namespace BOC.HeightShama
open Finset

theorem orbitMean {I : Type} (s : Finset I) (m : ℝ) (f : I → ℝ)
    (hm : m = s.card) (hp : 0 < m) :
    ∑ i ∈ s, (f i - (∑ j ∈ s, f j)/m) = 0 := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hm, mul_div_cancel₀ _ hp.ne', sub_self]

theorem integerCenter {I : Type} (s : Finset I)
    (f : I → ℤ) (i : I) :
    (∑ j ∈ s, (f i - f j)) = (s.card:ℤ)*f i - ∑ j ∈ s, f j := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem twice {I : Type} (s : Finset I) (f : I → ℤ) (i : I) :
    let g := fun k => (s.card:ℤ)*f k - ∑ j ∈ s, f j
    (s.card:ℤ)*g i - ∑ k ∈ s, g k = (s.card:ℤ)*g i := by
  dsimp
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sub_self, sub_zero]

theorem twoRoots (p b : ℝ) (hp : 1 < p) :
    (1-(2-b)/p)*(p/(p-1))^2 = 1+(p*b-1)/(p-1)^2 := by
  have : 0 < p-1 := by linarith
  have : 0 < p := by linarith
  field_simp
  ring

theorem oneRoot (p b : ℝ) (hp : 1 < p) :
    (1-(1-b)/(p-1))*(p/(p-1)) = 1+(p*b-1)/(p-1)^2 := by
  have : 0 < p-1 := by linarith
  field_simp
  ring

theorem centered (x y a b : ℝ) :
    (x-a)*(y-b) = x*y - x*b - a*y + a*b := by ring

theorem transfer (x y z t a e : ℝ) (hx : |x-a| ≤ e) (hy : |y-a| ≤ e)
    (hz : |z-a| ≤ e) :
    |(t-a)-(t-x-y+z)| ≤ 3*e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem decay (a h : ℝ) (ha : 0 ≤ a) (hh : 1 ≤ h) :
    a/h ≤ a := div_le_self ha hh

#print axioms orbitMean
#print axioms integerCenter
#print axioms twice
#print axioms twoRoots
#print axioms oneRoot
#print axioms centered
#print axioms transfer
#print axioms decay

end BOC.HeightShama
