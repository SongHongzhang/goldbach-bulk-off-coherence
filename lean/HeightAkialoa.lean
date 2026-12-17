import Mathlib

namespace BOC.HeightAkialoa

open Finset

theorem support {ι : Type*} (s : Finset ι) (w q : ι → ℂ)
    (h : ∀ j ∈ s, w j = 0 ∨ q j = 0) :
    ∑ j ∈ s, w j * q j = 0 := by
  exact Finset.sum_eq_zero fun j hj => mul_eq_zero.mpr (h j hj)

theorem convolution {ι : Type*} (s : Finset ι) (r : ℕ)
    (z w : ι → ℂ) (c : ℕ → ℂ) :
    ∑ j ∈ s, w j * (∑ l ∈ range r, c l * z j ^ l) =
    ∑ l ∈ range r, c l * (∑ j ∈ s, w j * z j ^ l) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem omission (x y : ℂ) (h : x = y) (hy : y ≠ 0) :
    1-x/y = 0 := by rw [h, div_self hy, sub_self]

theorem reverse (k r j : ℕ) :
    k-(r+j) = k-r-j := by omega

theorem nextUpper (r j : ℝ) (hr : 1 ≤ r) (hj : 0 ≤ j) :
    (r+j)/(j+1) * (2/(r+j+2)) ≤ 2/(j+1) := by
  field_simp
  linarith

theorem nextLower (r j : ℝ) (hr : 0 ≤ j) (hj : j < r) :
    (r-j)/(j+1) * (2/(r-j+1)) ≤ 2/(j+1) := by
  have : 0 < r-j+1 := by linarith
  have hp : 0 < j+1 := by linarith
  field_simp
  linarith

theorem orthogonal (z : ℂ) (k : ℕ) (hk : z^k = 1) :
    ∑ j ∈ range k, z^j = if z = 1 then (k:ℂ) else 0 := by
  split
  next h => simp [h]
  next h =>
    have e := geom_sum_mul z k
    rw [hk, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr h)

#print axioms support
#print axioms convolution
#print axioms omission
#print axioms reverse
#print axioms nextUpper
#print axioms nextLower
#print axioms orthogonal

end BOC.HeightAkialoa
