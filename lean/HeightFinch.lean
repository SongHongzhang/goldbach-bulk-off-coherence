import Mathlib

namespace BOC.HeightFinch

open Finset

theorem separation (l a b u v : ℤ) (h : l*(a*b-u*v) = b*v)
    (hp : 0 < b*v) (hl : b*v < l) : False := by
  have h1 : l ∣ b*v := ⟨a*b-u*v, h.symm⟩
  exact (not_le.mpr hl) (Int.le_of_dvd hp h1)

theorem shortMultiple (p a : ℤ) (ha : |a| < p)
    (hd : p ∣ a) : a = 0 := by
  by_contra h
  have h1 : p ∣ |a| := by
    rcases le_total 0 a with h0|h0
    · rwa [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0]
      exact dvd_neg.mpr hd
  exact (not_le.mpr ha) (Int.le_of_dvd (abs_pos.mpr h) h1)

theorem adjacent (x : ℤ) : (x+1) - (-x) = 2*x+1 := by ring

theorem kernel (x y a : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x*a*y = 0 ↔ a = 0 := by simp [hx,hy]

theorem residue (i j : ℕ) (hi : i = 1 ∨ i = 5) (hj : j = 1 ∨ j = 5) :
    ((i+j)%6 = 0 ↔ i ≠ j) ∧ ((i+j)%6 = 2 ↔ i = 1 ∧ j = 1) ∧
    ((i+j)%6 = 4 ↔ i = 5 ∧ j = 5) := by omega

theorem signedMean (s : ℝ) :
    s/4 - (s/2+s/4)/2 = -(3/4)*(s/6) := by ring

theorem density (N B C : ℝ) (hc : 0 < C)
    (h : -(N/2)-C*B ≤ -(2/3)*N) : N/(6*C) ≤ B := by
  apply (div_le_iff₀ (by positivity : 0 < 6*C)).mpr
  linarith

theorem lower (x a n C : ℝ) (ha : a ≤ C*n) (hx : 0 ≤ x) :
    -C*n ≤ x-a := by linarith

theorem fail (x n : ℝ) (hn : 0 < n) (hx : x ≤ -n/2) :
    x < -n/1152 := by linarith

#print axioms separation
#print axioms shortMultiple
#print axioms adjacent
#print axioms kernel
#print axioms residue
#print axioms signedMean
#print axioms density
#print axioms lower
#print axioms fail

end BOC.HeightFinch
