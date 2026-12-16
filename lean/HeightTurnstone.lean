import Mathlib

namespace BOC.HeightTurnstone
open Finset

theorem overlap (x y c t u : ℝ) (h' : 0 < y)
    (hy : y ≤ 2*x) (hc : 0 < c) (ht : t ≤ c/(2*x)) (hu : u ≤ c/(2*y)) :
    t ≤ c/y ∧ u ≤ c/y := by
  constructor
  · exact ht.trans (div_le_div_of_nonneg_left hc.le h' hy)
  exact hu.trans (div_le_div_of_nonneg_left hc.le h' (by linarith))

theorem kernel (q m : ℝ) (h : 0 < m) :
    q*(m*(1/m)^2) = q/m := by field_simp

theorem coeff (a b c : ℝ) (hc : 0 ≤ c)
    (h : a^2 ≤ b*c) (h' : b ≤ 1) : a^2 ≤ c := by
  exact h.trans (mul_le_of_le_one_left hc h')

theorem support (a b r t : ℝ) (h : a ≤ b+3*r)
    (g : 4*r ≤ t) : a-t ≤ b-r := by linarith

theorem lastDrop (v u b l : ℝ) (h : b ≤ v) (g : u=v-l) :
    b-l ≤ u := by linarith

theorem commonFactor (n m s a : ℕ) (h : n=m+s) (g : a ∣ n)
    (hs : a ∣ s) : a ∣ m := by
  rw [h] at g
  exact (Nat.dvd_add_left hs).mp g

theorem secondMoment (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ)*∑ i ∈ s, (f i)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f)

theorem minCost (x y z u e : ℝ) (h : |x-y| ≤ e) (g : y ≤ z+u) :
    x ≤ z+u+e := by linarith [(abs_le.mp h).2]

#print axioms overlap
#print axioms kernel
#print axioms coeff
#print axioms support
#print axioms lastDrop
#print axioms commonFactor
#print axioms secondMoment
#print axioms minCost

end BOC.HeightTurnstone
