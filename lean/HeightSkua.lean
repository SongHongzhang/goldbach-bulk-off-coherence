import Mathlib

namespace BOC.HeightSkua

open Finset

theorem powerNorm (x y : ℤ) :
    (3*x-4*y)^2+(4*x+3*y)^2=25*(x^2+y^2) := by ring

theorem nonvanish (x y : ZMod 5) :
    (3*x-4*y) + 2*(4*x+3*y) = x+2*y := by
  have hv : (10 : ZMod 5) = 0 := by decide
  linear_combination x * hv

theorem twoCoordinates (x y a b : ℤ) :
    (x*a-y*b)^2 + (y*a+x*b)^2 = (x^2+y^2)*(a^2+b^2) := by ring

theorem foldBound (k B : ℕ) :
    let r := k % (2*B)
    let u := min r (2*B-r)
    u ≤ k ∧ 2*B*(k-u) ≤ k*k := by
  dsimp
  have hl := Nat.mod_le k (2*B)
  have hu : min (k % (2*B)) (2*B-k % (2*B)) ≤ k := le_trans (min_le_left _ _) hl
  refine ⟨hu, ?_⟩
  by_cases h : k < 2*B
  · rw [Nat.mod_eq_of_lt h]
    by_cases j : k ≤ B
    · rw [min_eq_left (by omega), Nat.sub_self, mul_zero]
      exact Nat.zero_le _
    · rw [min_eq_right (by omega)]
      have h1 : k - (2*B-k) + 2*B = 2*k := by omega
      zify at h1 ⊢
      nlinarith [sq_nonneg ((2:ℤ)*B-k)]
  · exact Nat.mul_le_mul (le_of_not_gt h) (Nat.sub_le _ _)

theorem overlap (B r : ℕ) (hr : r < 2*B) :
    B-r+(r-B) = B-min r (2*B-r) := by omega

theorem foldedSum {ι : Type*} (s : Finset ι) (k u : ι → ℕ) (B : ℕ)
    (h : ∀ i ∈ s, 2*B*(k i-u i) ≤ k i*k i) :
    2*B*(∑ i ∈ s, (k i-u i)) ≤ ∑ i ∈ s, k i*k i := by
  rw [mul_sum]
  exact sum_le_sum h

theorem rotationWeight (t : ℝ) :
    5*t+t/5-2*t = (16/5)*t := by ring

theorem profile (t s c u m : ℝ) :
    c*(1+t^2)+(m-2*c-2*u)*t+u*(t*s+t/s) =
    m*t+c*(1-t)^2+u*(t*s+t/s-2*t) := by ring

theorem slope (x y a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : x = a*c + b*d) (hr : y = a*c - b*d) :
    c = (x+y)/(2*a) ∧ d = (x-y)/(2*b) := by
  constructor
  · rw [eq_div_iff (by positivity : 2*a ≠ 0)]
    linarith
  · rw [eq_div_iff (by positivity : 2*b ≠ 0)]
    linarith

#print axioms powerNorm
#print axioms nonvanish
#print axioms twoCoordinates
#print axioms foldBound
#print axioms overlap
#print axioms foldedSum
#print axioms rotationWeight
#print axioms profile
#print axioms slope

end BOC.HeightSkua
