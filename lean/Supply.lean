import Mathlib

noncomputable section
namespace BOC.Supply
open Finset

theorem supply {d u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (h : u ≤ d ∨ d ≤ u*v) : d ≤ d^2/u+u*v := by
  rcases h with h | h
  · have t : d ≤ d^2/u := (le_div_iff₀ hu).mpr (by nlinarith)
    linarith [mul_nonneg hu.le hv]
  · linarith [div_nonneg (sq_nonneg d) hu.le]

theorem total {ι : Type*} (S : Finset ι) (d v : ι → ℝ) (u : ℝ)
    (h : ∀ i ∈ S, d i ≤ (d i)^2/u+u*v i) :
    ∑ i ∈ S, d i ≤ (∑ i ∈ S, (d i)^2)/u+u*∑ i ∈ S, v i := by
  simpa only [sum_add_distrib, sum_div, mul_sum] using sum_le_sum h

theorem balance {u c a b : ℝ} (hu : 0 < u) (ha : a ≤ c*u^3) (hb : b ≤ c*u) :
    a/u+u*b ≤ 2*c*u^2 := by
  have h : a/u ≤ c*u^2 := (div_le_iff₀ hu).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hb hu.le]

theorem trim {x d t : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) (hd : 0 ≤ d)
    (ht : 0 < t) (m : ℕ) :
    x*d ≤ t*x+d^(m+1)/t^m := by
  rcases le_total d t with h | h
  · nlinarith [div_nonneg (pow_nonneg hd (m+1)) (pow_nonneg ht.le m)]
  · have hv : d ≤ d^(m+1)/t^m := by
      rw [le_div_iff₀ (pow_pos ht m), pow_succ, mul_comm d]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h m) hd
    nlinarith

theorem mass {ι : Type*} (S : Finset ι) (d : ι → ℝ) :
    (∑ i ∈ S, d i)^2 ≤ (S.card:ℝ)*∑ i ∈ S, (d i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) d

theorem swap {a b : ℝ} : (a-b)^2+(b-a)^2=2*(a-b)^2 := by ring

theorem table {E c q : ℝ} (h : q=2*E-2*c) :
    2*E^2-2*c^2=2*E*q-q^2/2 := by rw [h]; ring

theorem vertex {a b x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x ≤ a) (hb : y ≤ b) :
    (x*b+a*y)/2 ≤ a*b-(a-x)*(b-y) := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hb), mul_nonneg hy (sub_nonneg.mpr ha)]

end BOC.Supply
#print axioms BOC.Supply.supply
#print axioms BOC.Supply.total
#print axioms BOC.Supply.balance
#print axioms BOC.Supply.trim
#print axioms BOC.Supply.mass
#print axioms BOC.Supply.swap
#print axioms BOC.Supply.table
#print axioms BOC.Supply.vertex
