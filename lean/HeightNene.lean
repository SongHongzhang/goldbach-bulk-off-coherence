import Mathlib

namespace BOC.HeightNene

theorem collapse (t a k : ℤ) :
    (1-t)*a+t*k=a+t*(k-a) := by ring

theorem cleared (t u v w : ℝ) (h : t ≠ 1) :
    (1-t)^3 * (1 + t/(1-t)*u + (t/(1-t))^2*v + (t/(1-t))^3*w)
     = (1-t)^3 + t*(1-t)^2*u + t^2*(1-t)*v + t^3*w := by
  have : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp

theorem block {R : Type} [Ring R] (d u v x y : R) :
    (d+u*v)*x + u*y - u*(v*x+y)=d*x := by noncomm_ring

theorem undo {R : Type} [Ring R] (v x y : R) : v*x+(y-v*x)=y := by abel

theorem mean (x y z : ℝ) (h : x ≤ y+z) (g : y ≤ x+z) :
    |x-y| ≤ z := by rw [abs_le]; constructor <;> linarith

theorem interval (x y z t : ℝ) (h : x ≤ y+z) (g : y ≤ x+z-t) :
    t-z ≤ x-y ∧ x-y ≤ z := by constructor <;> linarith

theorem scale (h n l c : ℝ) (hl : l ≠ 0) :
    h^2/(2*n*l) * (c*l)= c*h^2/(2*n) := by
  by_cases hn : n = 0
  · simp [hn]
  field_simp

#print axioms collapse
#print axioms cleared
#print axioms block
#print axioms undo
#print axioms mean
#print axioms interval
#print axioms scale

end BOC.HeightNene
