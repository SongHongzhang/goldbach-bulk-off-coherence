import Mathlib

namespace BOC.RoughBias
open Finset

theorem keep {m : ℝ} (hm : m ≠ 1) (c : ℝ) :
    (m-c)/(m-1)*1+(c-1)/(m-1)=1 := by
  field_simp
  ring

theorem mean {m : ℝ} (hm : m ≠ 1) (c : ℝ) :
    (m-c)/(m-1)*1+(c-1)/(m-1)*m=c := by
  field_simp
  ring

theorem transfer (c s t : ℝ) :
    c^2*s-c*s-c*s+t-(c-1)^2*s=t-s := by ring

theorem odd (a b t p : ℝ) :
    ((a-t)/2-p)*b = (a*b-t*b)/2-p*b := by ring

theorem mixed (c d s : ℝ) :
    (c*d*s-0)/2-d*s=(c/2-1)*d*s := by ring

theorem classes (a : ℝ) :
    6*(2*(a/2)^2)-6*(a/2)^2 = 3*a^2/2 := by ring

theorem lost (c : ℝ) :
    3*(c/2)^2/2 - 3*(c-1)^2/2 = 3*(2-c)*(3*c-2)/8 := by ring

theorem one :
    3*(2-(1:ℝ))*(3*1-2)/8=3/8 := by norm_num

theorem both {c : ℝ} (h : c/2-1 = 0) :
    c=2 ∧ 3*(2-c)*(3*c-2)/8=0 := by
  have : c=2 := by linarith
  subst c
  norm_num

end BOC.RoughBias
#print axioms BOC.RoughBias.keep
#print axioms BOC.RoughBias.mean
#print axioms BOC.RoughBias.transfer
#print axioms BOC.RoughBias.odd
#print axioms BOC.RoughBias.mixed
#print axioms BOC.RoughBias.classes
#print axioms BOC.RoughBias.lost
#print axioms BOC.RoughBias.one
#print axioms BOC.RoughBias.both
