import Mathlib

namespace BOC.HeightGarganey

open Finset

theorem calibration (u v w s d : ℝ) (hv : v ≠ 0) :
    w*(u/v)*(1-s*d)*v = w*u*(1-s*d) := by field_simp

theorem signCancel (s d w : ℝ) (hs : s^2 = 1) :
    s*(w - (1-s*d)*w) = d*w := by
  linear_combination d*w*hs

theorem diagonal (p a b : ℤ) :
    p-a+b=p-(a-b) := by ring

theorem branch (p q a b : ℤ) (h : 2*(a+b) < p-q) (hb : 0 ≤ b) :
    p+q+2*(p-a+b) < 4*(p-a+b) := by omega

theorem pay (p a b l : ℝ) :
    4*p-(4*(p-a+b)+max (a-b-l) 0) =
    4*((a-b)-max (a-b-l) 0/4) := by ring

theorem compare (a b l : ℝ) :
    |max (a-l) 0 - max (b-l) 0| ≤ |a-b| := by
  rw [abs_le]
  constructor <;> simp only [max_def] <;> split_ifs <;>
    linarith [abs_nonneg (a-b),neg_le_abs (a-b), le_abs_self (a-b)]

theorem budget (p q a e c : ℝ) :
    c*(q-4*p) ≤ a+e ↔ -e ≤ a+c*(4*p-q) := by constructor <;> intro h <;> linarith

#print axioms calibration
#print axioms signCancel
#print axioms diagonal
#print axioms branch
#print axioms pay
#print axioms compare
#print axioms budget

end BOC.HeightGarganey
