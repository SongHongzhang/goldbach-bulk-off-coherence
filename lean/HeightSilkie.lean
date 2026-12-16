import Mathlib

namespace BOC.HeightSilkie

theorem congruent (x y v p q : ℤ) (hs : x + y = v) (hq : q ∣ y)
    (hp : p ∣ x) : p ∣ x ∧ q ∣ x-v := by
  refine ⟨hp, ?_⟩
  rw [← hs, show x-(x+y) = -y by ring]
  exact dvd_neg.mpr hq

theorem smallPair (x y p q : ℝ) (hy : 0 < y) (hp : y ≤ p)
    (hq : 0 ≤ q) (h : p*q ≤ x*y) : q ≤ x := by
  apply le_of_mul_le_mul_right _ hy
  nlinarith [mul_le_mul_of_nonneg_right hp hq]

theorem triangular (r s u : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s ≤ u) :
    r ≤ u ∧ s ≤ u := by constructor <;> linarith

theorem area (x y : ℝ) :
    x^2/2-y^2/2 = (x-y)*(x+y)/2 := by ring

theorem densityCost (x v s u : ℝ) :
    x*v^2*s*(u^2/2)=x*s*(u*v)^2/2 := by ring

theorem tail (x a b c d e : ℝ) (h : x=a+b-c+e) (k : a=d+e) :
    x=b-(c-d)+2*e := by linarith

theorem remove (x a b c d e f : ℝ) (h : x=a+b-c+e) (k : a=d+f) :
    x=b-(c-d)+(e+f) := by linarith

theorem jointBound (x y u v a b : ℝ) (h : |x-y| ≤ a) (k : |u-v| ≤ b) :
    |(x-u)-(y-v)| ≤ a+b := by
  rw [abs_le] at *
  constructor <;> linarith

theorem near (x y : ℝ) (hx : 0 < x) (hy : x/2 ≤ y) :
    0 < x*y-y^2/2 ∨ 2*x ≤ y := by
  by_cases h : 2*x ≤ y
  · exact Or.inr h
  · left
    nlinarith [mul_pos (show 0 < y by linarith) (show 0 < 2*x-y by linarith)]

#print axioms congruent
#print axioms smallPair
#print axioms triangular
#print axioms area
#print axioms densityCost
#print axioms tail
#print axioms remove
#print axioms jointBound
#print axioms near
end BOC.HeightSilkie
