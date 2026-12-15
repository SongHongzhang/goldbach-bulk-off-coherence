import Mathlib

namespace BOC.RoughProjection
open Finset

theorem signProduct (l r b c m : ℝ) (hr : r^2 = 1) (hb : b=m)
    (hl : l = r*b*c) : -r*l*m = -b^2*c := by
  rw [hl, ← hb]
  linear_combination -b^2*c * hr

theorem proper (l w s : ℝ) (h : l^2 = 1) (e : s + l*w = 0) :
    -l*s = w := by
  linear_combination -l * e + w * h

theorem endpoint (H t u : ℝ) :
    (H-(2*t)) + 2*u = 2*u-2*(t-H/2) := by ring

theorem weight (a b u : ℝ) :
    (2*b-u*b^2) - (2*a-u*a^2) = (b-a)*(2-u*(a+b)) := by ring

theorem margin (a b u : ℝ) (ha : 0 < a) (hb : a < b) (hc : b < 1)
    (hu : 0 < u) (ht : u < 1) : 0 < u*(b-a)*(2-u*(a+b)) := by
  have h : 0 < 2-u*(a+b) := by nlinarith
  exact mul_pos (mul_pos hu (sub_pos.mpr hb)) h

theorem lower (m r t b : ℝ) (hm : 0 < m)
    (hr : |r| ≤ m/2) (ht : t = m+r) (hb : t^2 ≤ b) :
    m^2/4 ≤ b := by
  have a := (abs_le.mp hr).1
  nlinarith

theorem dual {ι : Type*} (s : Finset ι) (f p t : ι → ℝ)
    (hp : ∑ i ∈ s, (f i-p i)*t i = 0) :
    (∑ i ∈ s, f i*t i)^2 ≤ (∑ i ∈ s, (p i)^2) * ∑ i ∈ s, (t i)^2 := by
  simp only [sub_mul, sum_sub_distrib, sub_eq_zero] at hp
  rw [hp]
  exact sum_mul_sq_le_sq_mul_sq s p t

end BOC.RoughProjection
#print axioms BOC.RoughProjection.signProduct
#print axioms BOC.RoughProjection.proper
#print axioms BOC.RoughProjection.endpoint
#print axioms BOC.RoughProjection.weight
#print axioms BOC.RoughProjection.margin
#print axioms BOC.RoughProjection.lower
#print axioms BOC.RoughProjection.dual
