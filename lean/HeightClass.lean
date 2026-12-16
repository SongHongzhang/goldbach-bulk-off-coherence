import Mathlib

namespace BOC.HeightClass

open Finset

variable {ι : Type*}

theorem marked [DecidableEq ι] (s : Finset ι) (u v : ι → ℝ) :
    ∑ t ∈ s.powerset, (∏ i ∈ t, u i) * ∑ i ∈ t, v i =
    ∑ i ∈ s, (∑ t ∈ s.powerset, if i ∈ t then (∏ j ∈ t, u j) * v i else 0) := by
  classical
  rw [sum_comm (s := s)]
  refine sum_congr rfl ?_
  intro t ht
  rw [← sum_filter, show s.filter (· ∈ t) = t from
    Finset.ext fun i => by simp only [mem_filter]; exact and_iff_right_of_imp (fun h => mem_powerset.mp ht h)]
  rw [mul_sum]

theorem vanishing [DecidableEq ι] (s : Finset ι) (u v : ι → ℝ) (i j : ι)
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hu : u i = -1) (hv : u j = -1) :
    ∑ k ∈ s, v k * ∏ l ∈ s.erase k, (1 + u l) = 0 := by
  apply sum_eq_zero
  intro k _
  by_cases he : i = k
  · subst k
    rw [prod_eq_zero (mem_erase.mpr ⟨hne.symm, hj⟩) (by rw [hv]; ring), mul_zero]
  rw [prod_eq_zero (mem_erase.mpr ⟨he, hi⟩) (by rw [hu]; ring), mul_zero]

theorem blocked (p x : ℝ) (hp : 2 < p) :
    x/(p-1) = (1-1/(p-1)^2)*x*((p-1)/(p*(p-2))) := by
  have h : 0 < p-2 := by linarith
  have h' : 0 < p-1 := by linarith
  field_simp
  ring

theorem free (p : ℝ) (hp : 2 < p) :
    1/(p-1) / (1+1/(p-1)) = 1/p := by
  have h : 0 < p-1 := by linarith
  field_simp
  ring

theorem move (x y t : ℝ) (h : x+y=t) : |x| + |y-t| = 2*|x| := by
  rw [← h, show y-(x+y) = -x by ring, abs_neg]
  ring

theorem charge (s : Finset ι) (u v : ι → ℝ) :
    |(∑ i ∈ s, u i) - ∑ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem weights (p q x y : ℝ) (h : p+q=1) :
    p*(x-y)+q*(x-y)=x-y := by rw [← add_mul,h,one_mul]

#print axioms marked
#print axioms vanishing
#print axioms blocked
#print axioms free
#print axioms move
#print axioms charge
#print axioms weights
end BOC.HeightClass
