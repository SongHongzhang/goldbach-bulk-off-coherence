import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightBerthelot

theorem cells (a b t : ℝ) :
    t+(a-t)+(b-t)+(1-a-b+t)=1 ∧ t+(a-t)=a ∧ t+(b-t)=b := by
  constructor
  · ring
  constructor <;> ring

theorem valid (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ 1/2)
    (hy : b ≤ 1/2) (ht : 0 ≤ t) (hk : t ≤ 2*a*b) :
    0 ≤ a-t ∧ 0 ≤ b-t ∧ 0 ≤ 1-a-b+t := by
  have u := mul_le_mul_of_nonneg_left hy ha
  have v := mul_le_mul_of_nonneg_left hx hb
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem excess (a b : ℝ) : 2*a*b-a*b=a*b ∧ 0-a*b= -(a*b) := by
  constructor <;> ring

theorem atCenter (n x : ℤ) : x+(n-x)=n ∧ x-(n-x)=2*x-n := by
  constructor <;> ring

theorem difference (c p a b t : ℝ) :
    (c+2*p*a-b*t)-(c-b*t)=2*p*a := by ring

theorem absoluteCost (x y : ℝ) : |x-y| ≤ |x|+|y| := abs_sub x y

theorem signs (s a b : ℝ) (hs : 0 < s) (ha : a ≤ -s+s/2) (hb : s-s/2 ≤ b) :
    a < 0 ∧ 0 < b := by constructor <;> linarith

#print axioms cells
#print axioms valid
#print axioms excess
#print axioms atCenter
#print axioms difference
#print axioms absoluteCost
#print axioms signs

end BOC.HeightBerthelot
