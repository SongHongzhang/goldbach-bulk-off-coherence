import Mathlib

namespace BOC.HeightAsh

open Finset

theorem exceptional {F : Type*} [Field F] (a b x y s t : F) (h : x ≠ y)
    (hs : a+s*x=b+s*y) (ht : a+t*x=b+t*y) : s=t := by
  have e : (s-t)*(x-y)=0 := by linear_combination hs-ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr h))

theorem translation {F : Type*} [CommRing F] (a b t : F) :
    a+t=0 → b+t=0 → a=b := by
  intro h g
  exact add_right_cancel (h.trans g.symm)

theorem separation (a b ε : ℝ) (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
    |a-b| ≤ 2*ε := by linarith [abs_sub a b]

theorem smallBox {ι : Type*} (x y : ι → ℝ) (d : ℝ)
    (hx : ∀ i, |x i| < d/3) (hy : ∀ i, |y i| < d/3)
    (hd : 0 < d) : ¬ ∃ i, d ≤ |x i-y i| := by
  rintro ⟨i, hi⟩
  linarith [hx i,hy i,abs_sub (x i) (y i)]

theorem productSum {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    (a : κ → ℝ) :
    (∑ x : ι → κ, ∏ i, a (x i)) = (∑ j, a j)^Fintype.card ι := by
  rw [← Fintype.prod_sum (fun (_ : ι) j => a j)]
  simp

theorem unitClose (a b c : ℝ) (hc : 1/2 ≤ c)
    (ha : |a-c| ≤ 1/16) (hb : |b-c| ≤ 1/16) :
    b ≠ 0 ∧ |a/b-1| < 1 := by
  have h : 0 < b := by linarith [(abs_le.mp hb).1]
  refine ⟨h.ne', abs_lt.mpr ?_⟩
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ h]
    linarith [(abs_le.mp ha).1]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ h]
    linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]

theorem countScale (h : ℝ) (hh : 0 < h) :
    (h^214 * h^4)/(h^40*h^200) = 1/h^22 := by field_simp

#print axioms exceptional
#print axioms translation
#print axioms separation
#print axioms smallBox
#print axioms productSum
#print axioms unitClose
#print axioms countScale

end BOC.HeightAsh
