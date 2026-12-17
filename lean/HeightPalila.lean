import Mathlib

namespace BOC.HeightPalila

open Finset

theorem double {ι : Type} [Fintype ι] (a : ι → ι → ℤ) :
    ∑ i, ∑ j, (a i j - a i i + (a j i - a j j)) =
    2*((∑ i, ∑ j, a i j) - Fintype.card ι * ∑ i, a i i) := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => a j i - a j j)]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

theorem trace (m x y c : ℤ) :
    m*x-y = m*(x-c)-(y-m*c) := by ring

theorem extract (s e m : ℤ) :
    (1-s)^3 + (1-s)^2*s*m + (1-s)*s^2*e =
    (1-s)^2*((1-s)+s*m)+(1-s)*s^2*e := by ring

theorem linear (p x y : ℤ) :
    (1+p*x)*(1+p*y)=1+p*(x+y)+p^2*(x*y) := by ring

theorem inverse (p : ℤ) : (1+p)*(1-p)=1-p^2 := by ring

theorem centered (x y p : ℤ) (hx : 2*|x| < p)
    (hy : 2*|y| < p) (h : p ∣ x-y) : x=y := by
  by_contra hn
  have h1 : p ∣ |x-y| := by
    rcases le_total x y with h2|h2
    · rw [abs_of_nonpos (by omega : x-y ≤ 0)]
      exact dvd_neg.mpr h
    · rwa [abs_of_nonneg (by omega : 0 ≤ x-y)]
  have : p ≤ |x-y| := Int.le_of_dvd (abs_pos.mpr (by omega : x-y ≠ 0)) h1
  have h2 := abs_sub x y
  omega

#print axioms double
#print axioms trace
#print axioms extract
#print axioms linear
#print axioms inverse
#print axioms centered

end BOC.HeightPalila
