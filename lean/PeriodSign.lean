import Mathlib

namespace BOC.PeriodSign
open Finset

def sign (i : ℤ) : ℤ := if i % 2 = 0 then 1 else -1

theorem even (i : ℤ) : sign (-i) = sign i := by
  simp only [sign]
  split_ifs <;> omega

theorem reflect (i : ℤ) : sign i * sign (1-i) = -1 := by
  simp only [sign]
  split_ifs <;> norm_num <;> omega

theorem wrap (i k : ℤ) (h : -k ≤ i) (h' : i ≤ k) :
    sign i * sign (if 1-i > k then 1-i-(2*k+1) else 1-i) =
    if i = -k then 1 else -1 := by
  by_cases hi : i = -k
  · subst i
    rw [ite_eq_left (by omega : 1 - -k > k), ite_eq_left rfl,
      show 1 - -k - (2*k+1) = -k by omega]
    unfold sign
    split <;> norm_num
  · rw [ite_eq_right (by omega : ¬ 1-i > k), ite_eq_right hi]
    exact reflect i

theorem independent {K : Type*} [Field K] [NeZero (2:K)]
    (u : K) (hu : u ≠ 0) (c : K) (h : 2*u*c = 0) : c = 0 := by
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (NeZero.ne 2) hu)

theorem triple (x y z : ℝ) (a : x=1 ∨ x= -1) (b : y=1 ∨ y= -1)
    (c : z=1 ∨ z= -1) : -1 ≤ x*y+y*z+x*z := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;> norm_num

theorem barrier {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (hf : ∀ i ∈ s, f i=1 ∨ f i= -1)
    (hg : ∀ i ∈ s, g i=1 ∨ g i= -1)
    (hh : ∀ i ∈ s, h i=1 ∨ h i= -1)
    (e : (∑ i ∈ s, f i*g i) = ∑ i ∈ s, g i*h i)
    (d : (∑ i ∈ s, f i*g i) = ∑ i ∈ s, f i*h i) :
    -(s.card:ℝ) ≤ 3*(∑ i ∈ s, f i*g i) := by
  have t := sum_le_sum (s := s) fun i hi => triple _ _ _ (hf i hi) (hg i hi) (hh i hi)
  rw [sum_add_distrib, sum_add_distrib, ← e, ← d, sum_const, nsmul_eq_mul] at t
  linarith

theorem simplex {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    -(∑ i ∈ s, (a i)^2) ≤ ∑ i ∈ s, ∑ j ∈ s, (if i = j then 0 else a i*a j) := by
  classical
  have e : ∑ i ∈ s, ∑ j ∈ s, (if i = j then 0 else a i*a j) =
      (∑ i ∈ s, a i)^2 - ∑ i ∈ s, (a i)^2 := by
    rw [sq, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, ← sum_erase_add _ (fun j => a i * a j) hi, sq, add_sub_cancel_right]
    rw [← sum_erase_add _ (fun j => if i = j then 0 else a i * a j) hi]
    simp only [↓reduceIte, add_zero]
    exact sum_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)
  rw [e]
  linarith [sq_nonneg (∑ i ∈ s, a i)]

end BOC.PeriodSign
#print axioms BOC.PeriodSign.even
#print axioms BOC.PeriodSign.reflect
#print axioms BOC.PeriodSign.wrap
#print axioms BOC.PeriodSign.independent
#print axioms BOC.PeriodSign.triple
#print axioms BOC.PeriodSign.barrier
#print axioms BOC.PeriodSign.simplex
