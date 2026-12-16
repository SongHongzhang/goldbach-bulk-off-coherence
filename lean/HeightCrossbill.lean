import Mathlib
namespace BOC.HeightCrossbill
open Finset

theorem two (u v : ℂ) (h : 1-u*v ≠ 0) :
    (1-u)/(1-u*v)+u*((1-v)/(1-u*v))=1 ∧
    v*((1-u)/(1-u*v))+(1-v)/(1-u*v)=1 := by
  constructor <;> rw [← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

theorem cost (r : ℝ) (hr : 0 ≤ r) (h : r < 1) :
    2*((1+r)/(1-r*r))=2/(1-r) := by
  have u : 0 < 1-r*r := by nlinarith
  have w : 0 < 1-r := by linarith
  rw [← mul_div_assoc, div_eq_div_iff (ne_of_gt u) (ne_of_gt w)]
  ring

theorem separation (x y z K : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x+y ≥ z) (v : x^2 ≤ K) (g : 4*K < z^2) (hz : 0 ≤ z) :
    K < y^2 := by
  by_contra! e
  nlinarith [sq_nonneg (x-y)]

theorem unitWitness (x y : ℂ) (h : x*y=1) : (1-x*y)=0 := by rw [h,sub_self]

theorem normalized (x y : ℝ) (h : 0 < x) (g : 0 < y) :
    (x/(x+y)) + (y/(x+y))=1 := by
  rw [← add_div,div_self (by positivity)]

theorem scale (j r : ℕ) (hr : r ≤ j) :
    (j-r).factorial * r.factorial ≤ j.factorial := by
  have k : r.factorial * (j-r).factorial ≤ j.factorial := by
    calc
      _ ≤ j.choose r * (r.factorial * (j-r).factorial) :=
        Nat.le_mul_of_pos_left _ (Nat.choose_pos hr)
      _ = _ := by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hr]
  rwa [mul_comm]

theorem save (l q : ℕ) (h : 2*q ≤ l) :
    (l-q).factorial * (l-q)^q ≤ l.factorial := by
  let m := l-q
  have e : ∀ j : ℕ, m.factorial * m^j ≤ (m+j).factorial := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (m+j+1)]
      exact Nat.mul_le_mul ih (by omega)
  have u := e q
  have v : m+q=l := by unfold m; omega
  rw [v] at u
  exact u

theorem absorb (S e x : ℝ) (h : 1 ≤ S*x + e) (he : e ≤ 1/2) (hs : S ≤ 1)
    (hx : 0 ≤ x) : 1/2 ≤ x := by nlinarith

#print axioms two
#print axioms cost
#print axioms separation
#print axioms unitWitness
#print axioms normalized
#print axioms scale
#print axioms save
#print axioms absorb
end BOC.HeightCrossbill
