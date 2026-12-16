import Mathlib

namespace BOC.BitOrigin

open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem cancel (f : G → ℝ) (d : G) (h : ∀ z, f (z+d) = -f z) :
    ∑ z, f z = 0 := by
  have e : (∑ z, f (z+d)) = ∑ z, f z :=
    Equiv.sum_comp (Equiv.addRight d) f
  simp_rw [h, sum_neg_distrib] at e
  linarith

theorem orthogonal (f g : G → ℝ) (d : G) (h : ∀ z, f (z+d) = -f z)
    (k : ∀ z, g (z+d) = g z) : ∑ z, f z*g z = 0 := by
  exact cancel (fun z => f z*g z) d (by intro z; rw [h,k,neg_mul])

theorem ripple (a b t : ℝ) (h : t = 1 ∨ t = -1) :
    (if t = 1 then a else b) - (a+b)/2 = t*(a-b)/2 := by
  rcases h with rfl|rfl <;> norm_num <;> ring

omit [AddCommGroup G] in
theorem energy {ι : Type*} (s : Finset ι) (f : ι → G → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ z, f i z*f j z = 0) :
    ∑ z, (∑ i ∈ s, f i z)^2 = ∑ i ∈ s, ∑ z, (f i z)^2 := by
  classical
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sum_eq_single_of_mem i hi]
  exact fun j hj hji => h i hi j hj hji.symm

theorem meanCost (m n a b : ℝ) (hm : 0 < m) (hn : 0 < n)
    (h : a ≤ m*n*b^2) : a/(m^2*n) ≤ b^2/m := by
  field_simp
  nlinarith

theorem cost (c h x y : ℝ) (hc : 0 ≤ c)
    (p : x^2 ≤ h) (q : y^2*h ≤ c^2) : x*y ≤ c := by
  have a : (x*y)^2 ≤ c^2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right p (sq_nonneg y)).trans (by rwa [mul_comm])
  nlinarith

theorem remove {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, |f i| ≤ g i) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

#print axioms cancel
#print axioms orthogonal
#print axioms ripple
#print axioms energy
#print axioms meanCost
#print axioms cost
#print axioms remove
end BOC.BitOrigin
