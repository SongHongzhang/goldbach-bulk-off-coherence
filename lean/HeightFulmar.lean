import Mathlib
namespace BOC.HeightFulmar
open Finset

theorem marker (a b : Bool) :
    (if a && b then a.toNat+b.toNat else 2*(a.toNat+b.toNat)) =
      if a || b then 2 else 0 := by cases a <;> cases b <;> decide

theorem foldSign (a : ℤ) (ha : a^2 = 1) (x y : ℤ) :
    (a*x)*(a*y)=x*y := by linear_combination x*y*ha

theorem filterZero (z : ℂ) (m : ℕ) (hz : z^m = 1) (hn : z ≠ 1) :
    ∑ j ∈ range m, z^j = 0 := by
  apply (mul_eq_zero.mp (show (∑ j ∈ range m, z^j)*(z-1)=0 by
    rw [geom_sum_mul, hz, sub_self])).resolve_right
  exact sub_ne_zero.mpr hn

theorem paired (a b : ℝ) (r : ℕ) :
    ((a+b)^(2*r)+(a-b)^(2*r))/2 =
      ∑ j ∈ range (2*r+1), (if Even j then b^j*a^(2*r-j)*↑((2*r).choose j) else 0) := by
  rw [sub_eq_add_neg, add_comm a b, add_comm a (-b), add_pow, add_pow,
      ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    rw [h.neg_pow]
    ring
  · rename_i h
    rw [(Nat.not_even_iff_odd.mp h).neg_pow]
    ring

theorem multiplicity {ι : Type*} (s : Finset ι) (M A : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ M i ∧ M i ≤ A i) :
    ∑ i ∈ s, M i ^ 2 ≤ ∑ i ∈ s, M i * A i := by
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (h i hi).2 (h i hi).1

theorem costs (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem test {ι : Type*} (s t : Finset ι) (h : t.card < s.card) :
    ∃ i ∈ s, i ∉ t := by
  by_contra! ht
  exact (not_lt_of_ge (card_le_card ht)) h

theorem common (x y a b e : ℝ) (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) :
    x-y-2*e ≤ a-b := by linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]

#print axioms marker
#print axioms foldSign
#print axioms filterZero
#print axioms paired
#print axioms multiplicity
#print axioms costs
#print axioms test
#print axioms common
end BOC.HeightFulmar
