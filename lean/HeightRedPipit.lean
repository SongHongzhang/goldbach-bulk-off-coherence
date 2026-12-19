import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightRedPipit

theorem rowBound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ 2*b) (h : b^2 ≤ a*c) : b ≤ 2*a := by
  by_cases hz : b=0
  · linarith
  · have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
    apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_le_mul_of_nonneg_left hc ha]

theorem boxCost (m u v : ℝ) (hv : 0 ≤ v) (hm : u+v ≤ 2*m) :
    12+8*m ≤ 16*(1+m)-4*(1+u) ∧
    8+8*m ≤ 16*(1+m)-4*(1+u)-4*(1+v) := by
  constructor <;> linarith

theorem unique (m u v : ℝ) (hm : 0 ≤ m) (h : u+v ≤ 2*m)
    (he : 16*(1+m)-4*(1+u)-4*(1+v) ≤ 8) : m=0 := by linarith

theorem rectangle (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    min a b/(a*b) = 1/max a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]; field_simp
  · rw [min_eq_right h,max_eq_left h]; field_simp

theorem productMean {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (h : ∑ i ∈ s, u i = 0) : ∑ i ∈ s, ∑ j ∈ s, u i*v j = 0 := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,h,zero_mul]

theorem projectionCost (a b : ℝ) (h : a = 0) :
    1+2*a+b=1+b := by linarith

theorem support (x y : ℝ) (hx : 1 < x) (h : x+y ≤ 2) : y < 1 := by linarith

#print axioms rowBound
#print axioms boxCost
#print axioms unique
#print axioms rectangle
#print axioms productMean
#print axioms projectionCost
#print axioms support

end BOC.HeightRedPipit
