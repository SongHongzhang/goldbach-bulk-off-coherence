import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepShift

theorem translate (a b d : ℝ) : min (a-d) (b-d)=min a b-d := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_right h d)]
  · rw [min_eq_right h, min_eq_right (sub_le_sub_right h d)]

theorem common (a b c d : ℝ) :
    (a+c)*(b+d) - (a-c)*(b-d) = 2*(a*d+b*c) := by ring

theorem cutoff (q t d j : ℕ) (hd : d ≤ t) (hj : t*j ≤ q) : d*j ≤ q :=
  (Nat.mul_le_mul_right j hd).trans hj

theorem realSign (a b : ℝ) : (a+b)^2-(a-b)^2 = 4*a*b := by ring

theorem margin (a : ℝ) (ha : 3/2 ≤ a) :
    0 < (a-1)/(2*a^2)-1/(4*(a+1)) := by
  have hp : 0 < a := by linarith
  have h : 0 < a+1 := by linarith
  rw [sub_pos]
  field_simp
  nlinarith

theorem drift (a d : ℝ) (ha : 0 < a) (hd : d < a) :
    (a+1-2*d)/(2*(a-d))-(a+1)/(2*a) =
      -(a-1)*d/(2*a*(a-d)) := by
  have h : 0 < a-d := by linarith
  field_simp
  ring

theorem gain (x y t a b : ℝ) (h : a ≤ x) (hp : 0 ≤ t)
    (hy : y=t*x-b) : t*a-b ≤ y := by
  rw [hy]
  linarith [mul_le_mul_of_nonneg_left h hp]

theorem absorb (v c h e : ℝ) (hh : 0 < h)
    (he : e ≤ c/(2*h)) (hv : c/h-e ≤ v) : c/(2*h) ≤ v := by
  have ht : c/h = 2*(c/(2*h)) := by field_simp
  linarith

#print axioms translate
#print axioms common
#print axioms cutoff
#print axioms realSign
#print axioms margin
#print axioms drift
#print axioms gain
#print axioms absorb

end BOC.HeightStepShift
