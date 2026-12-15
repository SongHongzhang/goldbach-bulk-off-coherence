import Mathlib

namespace BOC.ReflectedSum
open Finset

theorem unit (u v s : ZMod 3) (hv : v ≠ 0) :
    u*v+s = (u+s*v)*v := by
  have h : v*v = 1 := by revert v; decide
  rw [add_mul, mul_assoc, h, mul_one]

theorem linear (u v s : ZMod 3) (hv : v ≠ 0) :
    u*v+s ≠ 0 ↔ u+s*v ≠ 0 := by
  rw [unit u v s hv]
  simp [hv]

theorem noRun {K : Type*} [Field K] {ι : Type*} (S : Finset ι)
    (b : ι → K) (hb : Function.Injective b)
    (a : ι → K) (h : ∀ j : ℕ, j < S.card → ∑ i ∈ S, a i * b i ^ j = 0) :
    ∀ i ∈ S, a i = 0 := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at h
    have g : ∀ i ∈ S, a i * (b i-b x) = 0 := by
      apply ih (fun i => a i * (b i-b x))
      intro j hj
      have h1 := h (j+1) (by omega)
      have h0 := h j (by omega)
      rw [sum_insert hx, pow_succ] at h1
      rw [sum_insert hx] at h0
      have e : ∑ i ∈ S, a i * (b i-b x)*b i^j =
          (∑ i ∈ S, a i * b i^(j+1)) - (∑ i ∈ S, a i * b i^j)*b x := by
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
      rw [e]
      linear_combination h1 - b x * h0
    have z : ∀ i ∈ S, a i = 0 := by
      intro i hi
      exact (mul_eq_zero.mp (g i hi)).resolve_right
        (sub_ne_zero.mpr (hb.ne (show i ≠ x from fun he => hx (he ▸ hi))))
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · have h0 := h 0 (by omega)
      rw [sum_insert hx, sum_eq_zero (fun j hj => by rw [z j hj, zero_mul])] at h0
      simpa using h0
    · exact z i hi

theorem shifted {K : Type*} [Field K] {ι : Type*} (S : Finset ι)
    (b : ι → K) (hb : Function.Injective b) (hn : ∀ i ∈ S, b i ≠ 0)
    (a : ι → K) (m : ℕ)
    (h : ∀ j : ℕ, j < S.card → ∑ i ∈ S, a i * b i ^ (m+j) = 0) :
    ∀ i ∈ S, a i = 0 := by
  have z := noRun S b hb (fun i => a i * b i ^ m) (by
    intro j hj
    simpa only [pow_add, mul_assoc] using h j hj)
  exact fun i hi => (mul_eq_zero.mp (z i hi)).resolve_right (pow_ne_zero m (hn i hi))

theorem density (p t r : ℕ) (ht : 1 ≤ t) (h : p ≤ t*r) (hpt : 2*t ≤ p) :
    p ≤ 2*t*(r-1) := by
  have : 2 ≤ r := by
    by_contra! hr
    have := Nat.mul_le_mul_left t (show r ≤ 1 by omega)
    omega
  have hh := Nat.mul_le_mul_left t (show r ≤ 2*(r-1) by omega)
  rw [← mul_assoc, mul_comm t 2] at hh
  exact h.trans hh

end BOC.ReflectedSum
#print axioms BOC.ReflectedSum.unit
#print axioms BOC.ReflectedSum.linear
#print axioms BOC.ReflectedSum.noRun
#print axioms BOC.ReflectedSum.shifted
#print axioms BOC.ReflectedSum.density
