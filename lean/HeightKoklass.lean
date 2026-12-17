import Mathlib

namespace BOC.HeightKoklass

theorem first (K C D g : ℤ) (h : 2*D ≤ 2*C) (hg : -D ≤ 2*g)
    (hu : 2*g ≤ D) (e : ℤ) (he : e = 0 ∨ e = 1) :
    min (K-C+D*e) (min (K-C-2*g+D*(1-e)) (K+C-D*e)) =
      K-(C+2*e*g) := by
  rcases he with rfl|rfl <;> simp <;> omega

theorem nonneg (L C g : ℤ)  (hc : 3*L ≤ C)
    (hu : C ≤ 5*L) (hg : -L ≤ g) (hg' : g ≤ L) :
    0 ≤ 8*L-C-2*L ∧ 0 ≤ 8*L-C-2*g ∧ 0 ≤ 8*L+C-2*L := by omega

theorem determinant (K C D e : ℤ) :
    (K-C-D)+D*(1+e)+((K+C-D)+D*(1-e))=2*K := by ring

theorem net (u g e : ℤ) :
    -(u + 2*e*g) - (-(u+(2*e-1)*g)) = -g := by ring

theorem doubleStep (w r : ℝ) : max (2*w+2*r) 0 = 2*max (w+r) 0 := by
  rcases le_total 0 (w+r) with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 2*w+2*r), max_eq_left h]
    ring
  rw [max_eq_right (by linarith : 2*w+2*r ≤ 0), max_eq_right h, mul_zero]

theorem tail (w v t d e : ℝ) :
    (w+d)-(w-v-t/2-e)=v+d+t/2+e := by ring

theorem margin (s a h : ℝ) :
    s*h/2 - (s-a)*h/2=a*h/2 := by ring

#print axioms first
#print axioms nonneg
#print axioms determinant
#print axioms net
#print axioms doubleStep
#print axioms tail
#print axioms margin

end BOC.HeightKoklass
