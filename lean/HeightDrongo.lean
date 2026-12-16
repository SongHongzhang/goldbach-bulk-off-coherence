import Mathlib

namespace BOC.HeightDrongo
open Finset

theorem crossA (p q a c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : 2*(a+c) < p-q) :
    (a+q-c) - (min a c + min (p-a) (q-c)) = max (a-c) 0 := by omega

theorem crossB (p q a c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : 2*(a+c) < q-p) :
    (p-a+c) - (min a c + min (p-a) (q-c)) = max (c-a) 0 := by omega

theorem supply (p q a c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : 2*(a+c) < p-q) :
    max (a-c) 0 ≤ p-a-(q-c) ∧ q-c+a ≤ p-a := by omega

theorem restrictedCost (p q a c : ℤ) :
    4*(p-a+c)+(q-c+a) - (q-c + min a c) =
    4*(p-a+c)+max (a-c) 0 := by omega

theorem budget (d k : ℝ) :
    4*d-max (d-k) 0 ≤ 3*d+k := by
  have h := le_max_left (d-k) 0
  linarith

open Classical in
theorem divisors (s : Finset ℕ) (w l : ℕ → ℝ) (q : ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i) (hl : ∀ i ∈ s, 0 ≤ l i) :
    q*(∑ i ∈ s.filter (fun i => q < l i), w i) ≤ ∑ i ∈ s, w i*l i := by
  rw [mul_sum, sum_filter]
  apply sum_le_sum
  intro i hi
  split
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by assumption : q < l i).le (h i hi)
  · exact mul_nonneg (h i hi) (hl i hi)

theorem margin (p a : ℝ) (ha : a ≥ 7*p/8) :
    3*p/4-a ≤ -p/8 := by linarith

theorem recordDrop (u v a b h n m : ℝ) (hf : u-n*a+h*n < v-m*b+h*m) :
    u-v < (n-m)*(a-h)+m*(a-b) := by linarith

theorem force (d k a h e : ℝ) (h₁ : 3*d ≤ a-h+e)
    (h₂ : a-e ≤ 4*d-max (d-k) 0) :
    h-2*e ≤ k := by linarith [budget d k]

#print axioms crossA
#print axioms crossB
#print axioms supply
#print axioms restrictedCost
#print axioms budget
#print axioms divisors
#print axioms margin
#print axioms recordDrop
#print axioms force

end BOC.HeightDrongo
