import Mathlib

namespace BOC.HeightCoot

open Finset

theorem shiftedMinimum (c z : ℝ) :
    (c+min z 0)-(c-1-max z 0)=1+z := by
  rcases le_total z 0 with h|h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

theorem minCost (k h j : ℕ) (hle : h ≤ j) (s δ : ℝ) (hd : 0 ≤ δ) :
    s + ↑(k-j)*δ ≤ s + ↑(k-h)*δ := by
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left hle k) hd) s

theorem lossExample (δ : ℝ) (h : 0 < δ) (hb : δ < 1/2) :
    0 + δ < 1 ∧ δ + δ < 1 := by constructor <;> linarith

theorem signedSwap (a b u v : ℝ) :
    (a+u)^2+(b+v)^2-((a+v)^2+(b+u)^2)=2*(u-v)*(a-b) := by ring

theorem atBothPlaces (a b l z : ℝ) (h : a-b=(1+z)*l) :
    (a+l)^2+b^2-(a^2+(b+l)^2)=2*(1+z)*l^2 ∧
    b^2+(a+l)^2-((b+l)^2+a^2)=2*(1+z)*l^2 := by
  constructor <;> nlinarith [congrArg (fun t : ℝ => t*l) h]

theorem recover {ι : Type*} (R : Finset ι) (x z : ι → ℝ) (l : ℝ) (hl : l ≠ 0) :
    (∑ i ∈ R, z i) + R.card - (∑ i ∈ R, x i) -
      (∑ i ∈ R, 2*(1+z i)*l^2*(1-x i))/(2*l^2) =
      ∑ i ∈ R, x i*z i := by
  rw [show (R.card : ℝ) = ∑ _i ∈ R, (1 : ℝ) by simp, ← sum_add_distrib,
      ← sum_sub_distrib, Finset.sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  field_simp
  ring

theorem centered (r w W : ℂ) :
    (r-W)*(star r-star W)-(1-W)*(1-star W) -
    ((r-w)*(star r-star w)-(1-w)*(1-star w)) =
      (1-r)*(star W-star w)+(1-star r)*(W-w) := by ring

#print axioms shiftedMinimum
#print axioms minCost
#print axioms lossExample
#print axioms signedSwap
#print axioms atBothPlaces
#print axioms recover
#print axioms centered

end BOC.HeightCoot
