import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepPatch

theorem patch (F D z t s : ℝ) (hf : 0 < F) (hd : 0 < D)
    (ht : t=F*s) :
    ((F*D)^2*z+(F*D^2-t)^2)/(F*D)^2-D^2 = z-2*s+s^2/D^2 := by
  rw [ht]
  field_simp
  ring

theorem oddShift (x y : ℤ) :
    (2*x+1) - 2*y = 2*(x-y)+1 := by ring

theorem residue (m u a c y : ℝ) (hm : 0 < m) (hy : 0 < y) :
    y*(u-2*(2*m*a/y))/(4*m) - c = y*u/(4*m) - c - a := by
  field_simp
  ring

theorem split (b a f s r : ℝ) (h : b=a+f) (hs : a=s+r) :
    b-s=f+r := by linarith

theorem positiveSquare (s D : ℝ) :
    0 ≤ s^2/D^2 := div_nonneg (sq_nonneg s) (sq_nonneg D)

theorem transfer (u j o e : ℝ) (h : u-j=o+e)
    (hu : -1/2304 ≤ u) (ho : o ≤ 1/4608)
    (he : e ≤ 1/4608) : -1/1152 ≤ j := by linarith

theorem same (u j o e : ℝ) (h : u-j=o+e) (ho : -e ≤ o)
    (hu : u < -1/1152) : j < -1/1152 := by linarith

#print axioms patch
#print axioms oddShift
#print axioms residue
#print axioms split
#print axioms positiveSquare
#print axioms transfer
#print axioms same

end BOC.HeightStepPatch
