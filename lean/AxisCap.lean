import Mathlib

namespace BOC.AxisCap

open Finset

theorem cap (z t m v a e L : ℝ) (ha : z-t + m*v ≤ a+e)
    (hb : a ≤ (m+1)*v+L) : z-t ≤ v+e+L := by
  linarith

theorem bounded (m z e f D t v : ℝ) (hf : m*v + z-t ≤ f + D)
    (he : 0 ≤ e) :
    -(z-t)+D+e + max 0 (f-(m+1)*v) ≥ -v := by
  linarith [le_max_right (0:ℝ) (f-(m+1)*v)]

theorem square {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (G : ℝ)
    (hg : G ≠ 0) (ha : ∑ i ∈ s, a i * b i = 1)
    (hb : ∑ i ∈ s, (b i)^2 = G) :
    ∑ i ∈ s, (a i - b i/G)^2 = (∑ i ∈ s, (a i)^2) - 1/G := by
  simp_rw [show ∀ i, (a i - b i/G)^2 =
    (a i)^2 - (a i * b i)*(2/G) + (b i)^2 / G^2 by intro i; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, ha, hb]
  field_simp
  ring

theorem combine (z y s t a b E L : ℝ) (hz : z+a = s*L)
    (hy : y+b = t*L) :
    E+(z-s)-(y-t) = E+(L-1)*(s-t)+b-a := by
  linarith

theorem residual (a b α β z w e : ℝ) (ha : |a+z-α| ≤ e)
    (hb : |b+w-β| ≤ e) :
    |(z-w)-(α-β+b-a)| ≤ 2*e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem value (s t : ℝ) :
    2*(s+t/2)-(s+t)-t = s-t := by ring

end BOC.AxisCap
#print axioms BOC.AxisCap.cap
#print axioms BOC.AxisCap.bounded
#print axioms BOC.AxisCap.square
#print axioms BOC.AxisCap.combine
#print axioms BOC.AxisCap.residual
#print axioms BOC.AxisCap.value
