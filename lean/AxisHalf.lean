import Mathlib

namespace BOC.AxisHalf
open Finset

theorem half (x y : ℝ) :
    max x 0 - max (-x) 0 = x ∧ max y 0 + max (-y) 0 = |y| := by
  rw [abs_eq_max_neg]
  constructor <;> grind

theorem mass (t : ℝ) :
    Real.sin (Real.pi/2) - Real.sin (Real.pi/2 + t) = 1 - Real.cos t := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

theorem indicator (x : ℝ) : 0 ≤ Real.pi * max (Real.cos x) 0 := by
  exact mul_nonneg Real.pi_pos.le (le_max_right _ _)

theorem square (z : ℂ) :
    (z^2).re = z.re^2 - z.im^2 := by
  simp [pow_two, Complex.mul_re]

theorem sameFreq {d e u v : ℤ} (h : d = e) (hd : d ≠ 0)
    (hu : u*d = v*e) : u = v := by
  rw [← h] at hu
  exact mul_right_cancel₀ hd hu

theorem grid {s j : ℕ} (hj : j < s) :
    (2:ℕ)^j < 2^s := by exact pow_lt_pow_right₀ (by norm_num) hj

theorem outside {k Q : ℤ} (h : Q ∣ k) (hk : k ≠ 0) :
    Q ≤ |k| := by
  have h' : Q ∣ |k| := by
    rcases le_total 0 k with h'|h'
    · rwa [abs_of_nonneg h']
    · rw [abs_of_nonpos h']; exact dvd_neg.mpr h
  exact Int.le_of_dvd (abs_pos.mpr hk) h'

theorem diagonal {s x y z : ℝ} (hs : 0 < s) (h : z ≤ s*x + s^2*y) :
    z/s^2 ≤ x/s+y := by
  field_simp
  linarith
open Real

theorem semicircle {t : ℝ} (ht : 0 ≤ t) (hp : t ≤ π) :
    (∫ x in (π/2-t)..(π+π/2-t), max (cos x) 0) = 1-cos t := by
  have f : Continuous (fun x : ℝ => max (cos x) 0) := continuous_cos.max continuous_const
  have a : (∫ x in (π/2-t)..(π/2), max (cos x) 0) =
      ∫ x in (π/2-t)..(π/2), cos x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith : π/2-t ≤ π/2)]
    intro x hx
    exact max_eq_left (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1],hx.2⟩)
  have b : (∫ x in (π/2)..(π+π/2-t), max (cos x) 0) =
      ∫ _x in (π/2)..(π+π/2-t), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith : π/2 ≤ π+π/2-t)]
    intro x hx
    exact max_eq_right (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2]))
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (f.intervalIntegrable (π/2-t) (π/2)) (f.intervalIntegrable _ (π+π/2-t)), a, b,
      integral_cos, sin_sub, sin_pi_div_two, cos_pi_div_two]
  simp

#print axioms half
#print axioms mass
#print axioms indicator
#print axioms square
#print axioms sameFreq
#print axioms grid
#print axioms outside
#print axioms diagonal
#print axioms semicircle

end BOC.AxisHalf
