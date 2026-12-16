import Mathlib
namespace BOC.HeightCaracara
open Finset

theorem regroup (s q a b : ℝ) :
    7*(s+a-4*b) + 2*(4*s+a-10*b) + (3*s+3*q-30*b)
      -3*(6*s+q+3*a-30*b) = 12*b := by ring

theorem costs (v e m f b : ℝ) (h : 7*v+2*e+m-3*f=12*b) :
    12*max b 0 ≤ 7*max v 0 + 2*max e 0 + max m 0 + 3*max (-f) 0 := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 12)]
  apply max_le
  · linarith [le_max_left v 0,le_max_left e 0,le_max_left m 0,le_max_left (-f) 0]
  · linarith [le_max_right v 0,le_max_right e 0,le_max_right m 0,le_max_right (-f) 0]

theorem splitSign (x : ℝ) : |x| = 2*max x 0-x := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,max_eq_right h]; ring
  · rw [abs_of_nonneg h,max_eq_left h]; ring

theorem comp (x : ℝ) : |x|+x=2*max x 0 ∧ |x|-x=2*max (-x) 0 := by
  have e := splitSign (-x)
  rw [abs_neg] at e
  constructor <;> linarith [splitSign x]

theorem primeCost (x t : ℝ) : t-x ≤ |t-x| := le_abs_self _

theorem assemble (m u g p b e : ℝ)
    (l : |m-g-b| ≤ e) (t : m+2*u-b=p) :
    p ≤ g+2*u+e := by
  linarith [(abs_le.mp l).2]

theorem stability (g u p e C : ℝ) (a : p ≤ g+2*u+e)
    (b : u ≤ C*g+e) : p ≤ (1+2*C)*g+3*e := by linarith

theorem recover (Y k w t b P : ℝ) (h : w=P+(k-1)*Y-b) :
    (w-t)-((k-1)*Y-b-t) = P := by linarith

theorem metric (x t : ℝ) : |x|-|t| ≤ |x+t| := by
  have a := abs_add_le (x+t) (-t)
  rw [add_neg_cancel_right,abs_neg] at a
  linarith

#print axioms regroup
#print axioms costs
#print axioms splitSign
#print axioms comp
#print axioms primeCost
#print axioms assemble
#print axioms stability
#print axioms recover
#print axioms metric
end BOC.HeightCaracara
