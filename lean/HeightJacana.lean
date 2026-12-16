import Mathlib

namespace BOC.HeightJacana

open Finset

theorem calibration (s t : ℝ) (h : s^2=7) :
    23-8*(-s*(s*t/4))=23+14*t := by
  linear_combination 2*t*h

theorem mirror (s t : ℝ) (h : s^2=7) :
    23+8*(-s*(s*(-t)/4))=23+14*t := by
  linear_combination 2*t*h

theorem bracket (s a b : ℝ) (h : s^2=7) (u : a^2+b^2=1) :
    (-s*b-4)^2+(s*a)^2 = 23+8*s*b := by
  linear_combination (a^2+b^2)*h + 7*u

theorem scale (n c t : ℝ) (ht : t ≠ 0) (hn : n ≠ 0) :
    c*(7/t) = 2*c*n^2*((7/2)/(n^2*t)) := by
  field_simp

theorem padCost (M Q L a : ℝ) (hm : M ≠ 0) (hq : Q ≠ 0) (h : L=M*Q) :
    (M*a/L)^2=(a/Q)^2 := by rw [h]; field_simp

theorem floorGap (t s : ℝ) (h : t-s ≤ 1) : t < s+2 := by linarith

theorem pair (c z : ℝ) : (c+z)^2+(c-z)^2=2*c^2+2*z^2 := by ring

theorem interaction (c z x : ℝ) :
    ((c+z+x)^2+(c-z-x)^2)-((c+x)^2+(c-x)^2) -
    ((c+z)^2+(c-z)^2)+2*c^2=4*x*z := by ring

theorem weightedSum {ι : Type*} (I : Finset ι) (z : ι → ℝ) (l : ℝ) :
    ∑ i ∈ I, (23+14*z i*l) = 23*I.card+14*(∑ i ∈ I, z i)*l := by
  rw [sum_add_distrib, ← sum_mul, ← mul_sum]
  simp [mul_comm]

#print axioms calibration
#print axioms mirror
#print axioms bracket
#print axioms scale
#print axioms padCost
#print axioms floorGap
#print axioms pair
#print axioms interaction
#print axioms weightedSum

end BOC.HeightJacana
