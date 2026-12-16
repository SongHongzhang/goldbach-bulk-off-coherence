import Mathlib

namespace BOC.HeightRoll

open Finset

def triangle (b z : ℤ) : ℤ :=
  if z ≤ b then z else if z ≤ 3*b then 2*b-z else z-4*b

theorem odd (b z : ℤ) (hb : 0 < b) (hz : 0 ≤ z) (hu : z ≤ 4*b) :
    triangle b (4*b-z) = - triangle b z := by
  unfold triangle
  split_ifs <;> omega

theorem step (b z : ℤ) (hb : 0 < b) :
    triangle b (z+1) - triangle b z =
      if z < b ∨ 3*b ≤ z then 1 else -1 := by
  unfold triangle
  split_ifs <;> omega

theorem average (p m : ℝ) (h : p ≤ 1/16)
    (hm : m ≥ 1-2*p) : 7/8 ≤ m := by linarith

theorem err (u v t : ℝ)
    (h : |t| ≤ 2*u+2*v) : |t|/2 ≤ u+v := by linarith

theorem gain {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (a K : ℝ) (ha : ∀ i ∈ s, |f i| ≤ a) (h : ∀ i ∈ s, 0 ≤ g i)
    (he : ∑ i ∈ s, g i = K) :
    |∑ i ∈ s, f i * g i| ≤ a*K := by
  rw [← he, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (h i hi)]
  exact mul_le_mul_of_nonneg_right (ha i hi) (h i hi)

theorem sumError (u : ℕ → ℝ) (a b : ℝ) (n : ℕ)
    (h : ∀ j < n, |u j - a| ≤ b) :
    |∑ j ∈ range n, u j - n*a| ≤ n*b := by
  rw [show (n:ℝ)*a = ∑ _j ∈ range n, a by simp, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using (sum_le_sum (s:=range n) (fun j hj => h j (mem_range.mp hj)))

theorem rangeCost (m u p : ℝ)
    (h : |u| ≤ m*p) (hu : 1 ≤ |u|) : 1 ≤ m*p := hu.trans h

theorem scale (j d c a u b r : ℝ) (hr : 0 < r) (ha : 0 < a)
    (hj : j=c*d) (hu : u=2*r*d*a+b) :
    j=c/(2*r*a)*(u-b) := by rw [hj,hu]; field_simp; ring

#print axioms odd
#print axioms step
#print axioms average
#print axioms err
#print axioms gain
#print axioms sumError
#print axioms rangeCost
#print axioms scale
end BOC.HeightRoll
