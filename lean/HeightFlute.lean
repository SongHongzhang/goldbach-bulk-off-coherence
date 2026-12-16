import Mathlib

namespace BOC.HeightFlute

open Finset

theorem displaced (a k : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k) :
    0 ≤ (max (a-k) 0)^2-a^2+2*a*k ∧ (max (a-k) 0)^2-a^2+2*a*k ≤ k^2 := by
  rcases le_total 0 (a-k) with h | h
  · rw [max_eq_left h]
    constructor <;> nlinarith [sq_nonneg k]
  · rw [max_eq_right h]
    constructor <;> nlinarith [sq_nonneg (a-k)]

theorem center (s a n k : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (h : a^2+2*a*n ≤ s^2) (h' : (s-1)^2 ≤ a^2+2*a*n) :
    0 ≤ s^2-a^2-2*a*(n-k) ∧ s^2-a^2-2*a*(n-k) ≤ 2*s+2*a*k := by
  constructor <;> nlinarith [mul_nonneg ha hk]

theorem affine (n c k : ℝ) (hc : c^2 = c) :
    (n/2+n*c-2*k)^2-(n/2)^2 =
      2*n*(n*c-k)+4*k^2-4*n*c*k := by
  linear_combination n^2 * hc

theorem symmetric (K a r y : ℝ) :
    (((K+r)*y)^2+((K-r)*y)^2-((K+a)*y)^2-((K-a)*y)^2)/8 =
      y^2*(r^2-a^2)/4 := by ring

theorem normalize (a n u z : ℝ) (ha : a ≠ 0) (hn : n ≠ 0) (hu : u ≠ 0) :
    4 / (n*a*u^2) * (u^2/4 * (2*a*z)) = 2*z/n := by
  field_simp

theorem reserve (x a : ℝ) (ha : 0 < a) (hx : 1048576*x ≤ a) :
    4*x/a ≤ 1/262144 := by
  rw [div_le_iff₀ ha]
  linarith

theorem sizeFloor (a b c K n : ℝ) (h : 1 ≤ a^2-b^2)
    (h' : n*(a^2-b^2) ≤ 2*(c^2-a^2)) (hn : 0 ≤ n)
    (hc : 0 ≤ c) (hK : c ≤ K) : n ≤ 2*K^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h hn, sq_nonneg a]

theorem orientation (w j m e : ℝ) (h : w-m-j ≤ 1/262144+e)
    (hu : m-1/2304 ≤ w) (he : e ≤ 1/4608) : -1/1152 ≤ j := by linarith

#print axioms displaced
#print axioms center
#print axioms affine
#print axioms symmetric
#print axioms normalize
#print axioms reserve
#print axioms sizeFloor
#print axioms orientation

end BOC.HeightFlute
