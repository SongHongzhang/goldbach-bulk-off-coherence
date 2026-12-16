import Mathlib
namespace BOC.HeightWhistler
open Finset

theorem largeFactor (p x n : ℕ) (h : p ∣ x) (u : n < 2*p)
    (v : x ≤ n) (w : 0 < x) : p = x := by
  obtain ⟨k,rfl⟩ := h
  by_cases hk : 2 ≤ k
  · have := Nat.mul_le_mul_left p hk
    omega
  have e : k = 1 := by by_contra hn; interval_cases k <;> simp_all
  simp [e]

theorem uniqueEnd (x y n : ℕ) (h : x+y=n) (u : x ≠ y) :
    (n < 2*x ∧ 2*y < n) ∨ (n < 2*y ∧ 2*x < n) := by omega

theorem signs (p q : ℤ) (hp : p^2=1) (hq : q^2=1) :
    (p*q)*(p*q)=1 := by rw [← sq,mul_pow,hp,hq,one_mul]

theorem isometry (s : ℤ) (z : ℂ) (h : s^2=1) : ‖(s:ℂ)*z‖=‖z‖ := by
  have u : s=1 ∨ s= -1 := by
    have : (s-1)*(s+1)=0 := by nlinarith
    rcases mul_eq_zero.mp this with k|k <;> omega
  rcases u with rfl|rfl <;> simp

theorem rootGap (b v n : ℤ) (h : v ≠ n) :
    (-b)*(n-v)-b*v = -b*n ∧ n-v ≠ 0 := by
  constructor
  · ring
  · exact sub_ne_zero.mpr h.symm

theorem weightedRows {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, |f i-g i| ≤ 2) :
    |(∑ i ∈ s, f i)-(∑ i ∈ s, g i)| ≤ (s.card:ℝ)*2 := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum h)

theorem negative (A C D B : ℝ) (h : A ≤ -C) (g : -D ≤ B) (v : D < C) :
    A-B < 0 := by linarith

theorem missing (x y C r : ℝ) (u : x ≤ 0) (v : -C ≤ y) (h : C < r) :
    x-y < r := by linarith

#print axioms largeFactor
#print axioms uniqueEnd
#print axioms signs
#print axioms isometry
#print axioms rootGap
#print axioms weightedRows
#print axioms negative
#print axioms missing
end BOC.HeightWhistler
