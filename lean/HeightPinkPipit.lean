import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightPinkPipit

theorem mixed (a : ℝ) : -a-a+(1-a)*a = -(1+a)*a := by ring

theorem conditional (a : ℝ) :
    a*(-1)+(1-a)*a = -a^2 ∧ a+(1-a)*a^2 = a*(1+a-a^2) := by
  constructor <;> ring

theorem block (a x y : ℝ) (ha : 0 ≤ a) :
    (1-a)*(x^2+y^2) ≤ x^2+y^2-2*a*x*y := by
  nlinarith [mul_nonneg ha (sq_nonneg (x-y))]

theorem weightedCross {ι : Type*} (s : Finset ι) (w h k : ι → ℝ)
    (hz : ∑ i ∈ s, w i*h i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, w i*h i*(w j*k j) = 0 := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,hz,zero_mul]

theorem weightedProjection (d r t b : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (ht : t ≤ b*r) (hc : r^2 ≤ d*t) : r ≤ b*d := by
  by_cases h : r=0
  · rw [h]; exact mul_nonneg hb hd
  · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_le_mul_of_nonneg_left ht hd]

theorem outside (a b c u m : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hc : b*c ≤ a) (hu : u ≤ c*m) : 0 ≤ a*m-b*u := by
  nlinarith [mul_le_mul_of_nonneg_right hc hm, mul_le_mul_of_nonneg_left hu hb]

theorem inside (a b c u d t : ℝ) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hc : b*c ≤ a) (hu : u-2*t ≤ c*d) :
    a*t^2-b*(2*t) ≤ a*(t^2+d)-b*u := by
  nlinarith [mul_le_mul_of_nonneg_right hc hd, mul_le_mul_of_nonneg_left hu hb]

theorem leading (k : ℝ) : 64/2*(k/2)-8*(k/2)=12*k ∧
    64/2*(k/2)-2*8*(k/2)=8*k := by constructor <;> ring

#print axioms mixed
#print axioms conditional
#print axioms block
#print axioms weightedCross
#print axioms weightedProjection
#print axioms outside
#print axioms inside
#print axioms leading

end BOC.HeightPinkPipit
