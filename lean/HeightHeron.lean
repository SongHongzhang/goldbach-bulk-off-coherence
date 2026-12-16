import Mathlib

namespace BOC.HeightHeron

open Finset

theorem listBalance (N z : ℤ) : (N+z)-(N-z)=2*z := by ring

theorem binaryNorm (e : ℝ) (h : e^2=1) :
    (-7*e/4-4)^2+7*(3/4 : ℝ)^2 = 23+14*e := by
  linear_combination (49/16)*h

theorem extraBaseline (q d t : ℝ) :
    q*t + (1-t)*d = d+(q-d)*t := by ring

theorem mixing (p u d z D m : ℝ) (h : m ≠ 1) :
    p*D+(u-p)*(d*z-D)/(m-1) =
    ((m*p-u)*D+(u-p)*d*z)/(m-1) := by
  have hm : m-1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

theorem slope (p u m : ℝ) (hp : 1/10 ≤ p) (hu : u ≤ 1)
    (hm : 19 ≤ m) : 1/20 ≤ (m*p-u)/(m-1) := by
  apply (le_div_iff₀ (by linarith : 0 < m-1)).mpr
  nlinarith

theorem sample {ι : Type*} [DecidableEq ι] (s : Finset ι) (x z : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, x i * z j =
    (∑ i ∈ s, x i)*(∑ j ∈ s, z j) - ∑ i ∈ s, x i*z i := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_erase_eq_sub hi, ← Finset.mul_sum]

theorem branchCost (s : ℝ) :
    (1+s^4)-(s+s^3)= (1-s)*(1-s^3) ∧
    2*s^2-(s+s^3)= -s*(1-s)^2 := by
  constructor <;> ring

#print axioms listBalance
#print axioms binaryNorm
#print axioms extraBaseline
#print axioms mixing
#print axioms slope
#print axioms sample
#print axioms branchCost

end BOC.HeightHeron
