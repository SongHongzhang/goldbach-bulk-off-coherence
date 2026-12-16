import Mathlib
namespace BOC.HeightPewee
open Finset

theorem gap (d z : ℝ) (hd : 0 ≤ d) (ht : 2*d ≤ 1)
    (hz : 0 ≤ z) (hw : d*z ≤ 1) :
    |1-d-d*z| ≤ 1-d := by
  rw [abs_le]
  constructor <;> nlinarith

theorem blend (d a b t : ℝ) (h : b=t) :
    t-(1-d)*a-d*b = (1-d)*(t-a) := by rw [h]; ring

theorem coeff (d t z : ℝ) (ht : |t| ≤ 1) (hz : |z| ≤ 1-d) :
    |t*z| ≤ 1-d := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hz

theorem commute (s : Finset ℕ) (f g : ℕ → ℕ → ℝ) (t : ℕ → ℕ → ℝ)
    (x y : ℕ) :
    (∑ j ∈ s, g y j * ∑ i ∈ s, f x i*t i j) =
    ∑ i ∈ s, f x i * ∑ j ∈ s, g y j*t i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem hold (r m b e : ℝ) (u : |b| ≤ e) (v : m ≤ r+b) :
    m ≤ r+e := by linarith [(abs_le.mp u).2]

theorem tensorCost (x y d e : ℝ)
    (h : x ≤ (1-d)*y+e) :
    d*(x+y) ≤ (2-d)*(y-x)+2*e := by
  linarith only [h]

theorem primeTriangle (a b : ℝ) : |a|-|b| ≤ |a-b| := by
  have h := abs_sub_abs_le_abs_sub a b
  linarith

theorem spike (s : Finset ℕ) (v y : ℕ) (f : ℕ → ℝ)
    (hy : y ≤ v) (h : v-y ∈ s) :
    (∑ x ∈ s, if x+y=v then f x else 0) = f (v-y) := by
  have u : ∀ x : ℕ, x+y=v ↔ x=v-y := by intro x; omega
  simp only [u, sum_ite_eq', ite_eq_left h]

#print axioms gap
#print axioms blend
#print axioms coeff
#print axioms commute
#print axioms hold
#print axioms tensorCost
#print axioms primeTriangle
#print axioms spike
end BOC.HeightPewee
