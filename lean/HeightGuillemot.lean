import Mathlib

namespace BOC.HeightGuillemot
open Finset

theorem cycle (k e : ℕ) (h : 3 ≤ k) (he : e ≤ k) :
    2*e ≤ 3*(k-1) := by omega

theorem tree (k : ℕ) (h : 2 ≤ k) :
    2*(k-1)+1 ≤ 3*(k-1) := by omega

theorem selfOdd (d j : ℕ) (hd : d=1 ∨ 3 ≤ d)
    (hj : 1 ≤ j) (he : j ≤ d) :
    8*j+(d-j)*j ≤ 2*d*j+6 := by
  rw [Nat.sub_mul]
  have a := Nat.mul_le_mul_right j he
  have b : 8*j+d*j ≤ 2*d*j+6+j*j := by
    by_cases ht : d ≤ 2
    · have : d=1 := by omega
      have : j=1 := by omega
      subst d; subst j; decide
    by_cases h : j ≤ 3
    · interval_cases j <;> nlinarith
    nlinarith
  omega

theorem ownEven (d t : ℕ) (h : 4 ≤ d) (he : t+2 ≤ d) :
    8+t ≤ 2*d+2 := by omega

theorem assemble (s r u b l z t w e : ℤ)
    (hz : 0 ≤ z) (hr : s+6*z ≤ 6*r) (hl : 2*l ≤ 2*z+t)
    (hc : 8*e+8*b+t ≤ 2*w+s+6*u) :
    u+r+l ≤ w-4*(e+b)+4*(u+r) := by omega

theorem addZero (x y : ZMod 2) : x*y + x*y = 0 := by
  have h : (2:ZMod 2)=0 := by decide
  rw [← two_mul,h,zero_mul]

theorem drop (a c g i : ℤ) (h : a-g ≤ i+c) : a-c ≤ g+i := by omega

theorem fields (a c e r l : ℤ) (h : a-c ≤ r+l) (hr : r ≤ e) :
    max (a-c-l) 0 ≤ e ∨ e < 0 := by omega

theorem unavoidable (d k e a h t : ℝ) (hm : d ≤ e+k)
    (hu : 3*d ≤ a-h+t) (hl : a-t ≤ 4*d-e) :
    h-2*t ≤ k := by linarith

#print axioms cycle
#print axioms tree
#print axioms selfOdd
#print axioms ownEven
#print axioms assemble
#print axioms addZero
#print axioms drop
#print axioms fields
#print axioms unavoidable

end BOC.HeightGuillemot
