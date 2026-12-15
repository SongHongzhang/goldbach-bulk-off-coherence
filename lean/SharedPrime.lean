import Mathlib

namespace BOC.SharedPrime

open Finset

theorem spread {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, |f i * f j| ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  have h : ∀ a b : ℝ, |a*b| ≤ (a^2+b^2)/2 := by
    intro a b
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a+b), sq_nonneg (a-b)]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i)^2+(f j)^2)/2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h _ _
    _ = _ := by
      simp_rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring

theorem cov (x y a b c ε ρ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ ε) (h : |c-a*b| ≤ ε*a*b)
    (hua : a ≤ ρ) (hub : b ≤ ρ) :
    |(c-a*b)*x*y| ≤ ε*ρ*(a*x^2+b*y^2)/2 := by
  rw [abs_mul,abs_mul]
  calc
    _ ≤ ε*a*b*|x| *|y| := by gcongr
    _ ≤ ε*a*b*(x^2+y^2)/2 := by
      have hz : 2*|x| *|y| ≤ x^2+y^2 := by
        nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
      nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ ε*a*b by positivity)]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hub (show 0 ≤ ε*a*x^2 by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hua (show 0 ≤ ε*b*y^2 by positivity)
      linarith

theorem meanPart (v b s ε : ℝ) (hs : 0 ≤ s) (hb : b^2 ≤ v) (he : 0 ≤ ε) :
    (1-ε)*s*v ≤ s*(v-b^2)+(1-ε)*s*b^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg he hs)]

theorem separate (c x y u v : ℝ) (hy : 0 < y)
    (hu : y*u^2 ≤ v) (hv : |x| ≤ c*|u|) :
    v-2*x ≥ -c^2/y := by
  have hc : x ≤ c*|u| := (le_abs_self x).trans hv
  rw [ge_iff_le, div_le_iff₀ hy]
  nlinarith [sq_nonneg (y*|u|-c), mul_le_mul_of_nonneg_left hc hy.le,
    mul_le_mul_of_nonneg_left hu hy.le, congrArg (fun z => y^2*z) (sq_abs u)]

theorem compare (c p b r ε : ℝ) (h : c-p = b-r+ε) :
    c-p-ε = b-r := by linarith

theorem combined (a b u v ε : ℝ)
    (h₁ : u^2 ≤ a) (h₂ : v^2 ≤ b) (he : 0 ≤ ε) :
    2*ε*|u*v| ≤ ε*(a+b) := by
  rw [abs_mul]
  have h : 2*|u| *|v| ≤ a+b := by nlinarith [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  nlinarith [mul_le_mul_of_nonneg_left h he]

end BOC.SharedPrime
#print axioms BOC.SharedPrime.spread
#print axioms BOC.SharedPrime.cov
#print axioms BOC.SharedPrime.meanPart
#print axioms BOC.SharedPrime.separate
#print axioms BOC.SharedPrime.compare
#print axioms BOC.SharedPrime.combined
