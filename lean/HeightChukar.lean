import Mathlib
namespace BOC.HeightChukar
open Finset

theorem localFactor (z : ℝ) :
    (17/256)*(17*z-1) = (1-1/16^2)*((17*z-1)/15) := by ring

theorem ordinaryFactor (z : ℝ) :
    (17/256)*(15+z) = (1-1/16^2)*(1+z/15) := by ring

theorem modes {ι : Type*} (s : Finset ι) (w f g : ι → ℂ) :
    (∑ j ∈ s, w j * f j) * (∑ k ∈ s, w k * g k) =
    ∑ j ∈ s, ∑ k ∈ s, w j * w k * (f j * g k) := by
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem inject (b m : ℕ) (hb : 0 < b) :
    Function.Injective fun r : ℕ => b*r+m := by
  intro r s h
  exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel h)

theorem removePrime (v p : ℝ) : v*(1-1/p) = v-v/p := by ring

theorem weighted {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (c : ℝ) (h : ∀ i ∈ s, |f i| ≤ c) :
    |∑ i ∈ s, w i * f i| ≤ (∑ i ∈ s, |w i|)*c := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem compare (t a b u : ℝ) (hu : 0 ≤ u) (h : |t-(a-b)| ≤ u/4608) :
    a-u/2304 ≤ t+b := by
  linarith [(abs_le.mp h).1]

theorem transfer (sign x y z w : ℝ) (h : |x-y| ≤ w) :
    |(x-sign*z)-(y-sign*z)| ≤ w := by
  rwa [sub_sub_sub_cancel_right]

#print axioms localFactor
#print axioms ordinaryFactor
#print axioms modes
#print axioms inject
#print axioms removePrime
#print axioms weighted
#print axioms compare
#print axioms transfer
end BOC.HeightChukar
