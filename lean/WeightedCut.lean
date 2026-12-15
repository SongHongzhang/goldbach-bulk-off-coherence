import Mathlib

namespace BOC.WeightedCut
open Finset

theorem cut (i j r : ℕ) :
    r < min i j ↔ r < i ∧ r < j := lt_min_iff

theorem logSum {ι : Type*} (s : Finset ι) (a : ℕ → ℝ)
    (w : ι → ℝ) (b : ι → ℕ) (m : ℕ) (hm : ∀ i ∈ s, b i ≤ m) :
    (∑ i ∈ s, w i * a (b i)) = a 0 * (∑ i ∈ s, w i) +
      ∑ r ∈ range m, (a (r+1) - a r) * ∑ i ∈ s, if r < b i then w i else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := range m), ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h : (range m).filter (fun r => r < b i) = range (b i) := by
    ext r
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun hr => lt_of_lt_of_le hr (hm i hi)
  simp only [mul_ite_zero, ← sum_filter, h, ← sum_mul, sum_range_sub]
  ring

theorem center (z x y t p q : ℝ) :
    z - p*q*t = z - p/2*y - q/2*x + p*q/4*(4*t)
      + p/2*(y-2*q*t) + q/2*(x-2*p*t) := by ring

theorem first (s pp : ℝ) :
    (4*s - 2*s - 2*s + pp) - s = pp - s := by ring

theorem preserve (a b c d t : ℝ) :
    (a+t)+(b-t)=a+b ∧ (c-t)+(d+t)=c+d ∧
    (a+t)+(c-t)=a+c ∧ (b-t)+(d+t)=b+d := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem sensitive (a b c d t u v : ℝ) :
    ((a+t)+(b-t)+(c-t))*u+(d+t)*v - ((a+b+c)*u+d*v) = t*(v-u) := by ring

end BOC.WeightedCut
#print axioms BOC.WeightedCut.cut
#print axioms BOC.WeightedCut.logSum
#print axioms BOC.WeightedCut.center
#print axioms BOC.WeightedCut.first
#print axioms BOC.WeightedCut.preserve
#print axioms BOC.WeightedCut.sensitive
