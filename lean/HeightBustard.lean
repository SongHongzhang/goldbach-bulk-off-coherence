import Mathlib
namespace BOC.HeightBustard
open Finset

def bit (b : Bool) : ℤ := if b then 1 else 0

theorem pairSquare (p q r : Bool) :
    (bit p * (bit q-bit r))^2 = bit p * (bit q+bit r-2*bit q*bit r) := by
  cases p <;> cases q <;> cases r <;> decide

theorem isolate (x y : ℝ) (hx : x=1 ∨ x = -1) (hy : |y| ≤ 1/2) :
    1/4 ≤ (x-y)^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rcases hx with h|h <;> nlinarith [sq_nonneg (y-1/2), sq_nonneg (y+1/2)]

theorem sumCost {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (b : Finset ι) (hb : b ⊆ s) (h : ∀ i ∈ b, 1/4 ≤ (g i)^2) :
    (b.card:ℝ)/4 ≤ ∑ i ∈ s, (g i)^2 := by
  have ht := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at ht
  exact le_trans (by linarith : (b.card:ℝ)/4 ≤ ∑ i ∈ b, (g i)^2)
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _))

theorem move {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i) - (∑ i ∈ s, b i) = ∑ i ∈ s, (a i - b i) :=
  by rw [sum_sub_distrib]

theorem common (x y s n m : ℤ) (h : x+y=n) (hs : n=m+s) : x+(y-s)=m := by
  omega

theorem boundShift (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) :
    |z*(x-y)| ≤ z := by
  rw [abs_mul, abs_of_nonneg hz]
  exact mul_le_of_le_one_right hz (abs_le.mpr (by constructor <;> linarith))

theorem averaged (a b : ℝ) (h : 1/2 < |a-b|) (hb : b=0) : 1/2 < |a| := by
  simpa [hb] using h

theorem survivors (n u v w : ℝ) (hu : n ≤ u+v+w) (hv : v+w ≤ n/2) : n/2 ≤ u := by
  linarith

#print axioms pairSquare
#print axioms isolate
#print axioms sumCost
#print axioms move
#print axioms common
#print axioms boundShift
#print axioms averaged
#print axioms survivors
end BOC.HeightBustard
