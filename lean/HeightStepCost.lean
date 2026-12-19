import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepCost

theorem trim (mass badL badR keep : ℝ) (cut : mass ≤ keep + badL + badR)
    (a : 4*badL ≤ mass) (b : 4*badR ≤ mass) : mass/2 ≤ keep := by linarith

theorem exceptional (T A B M : ℝ) (ht : 0<T) (h : T*B ≤ A)
    (g : 4*A ≤ T*M) : 4*B ≤ M := by
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem localFactor (p k : ℝ) (hk : 0 ≤ k) :
    p * (p-k-1) ≤ (p-1)*(p-k) := by linarith

theorem matchBound (a e u v : ℝ) (hu : 0<u)
    (h : 4*e ≤ a*v) (g : a ≤ 2*u) (hv : 0≤v) : e/u ≤ v/2 := by
  apply (div_le_iff₀ hu).mpr
  linarith [mul_le_mul_of_nonneg_right g hv]

theorem edgeMean (a b e u : ℝ) (hu : 0<u) :
    u*(a*b+e/u)+(1-u)*(a*b)=a*b+e := by
  field_simp
  ring

theorem noReturn (m : ℝ) (hm : 3 < m) :
    1+2*(m-3)*(-1/(2*(m-3)))=0 := by
  have h : 0 < m-3 := by linarith
  field_simp
  ring

theorem sameGroup (l : ℝ) (hl : 0<l) :
    1/(2*l)-(1/l-1/(4*l))= -1/(4*l) := by
  field_simp
  ring

theorem otherGroup (l : ℝ) (hl : 0<l) :
    1/(2*l)-1/(4*l)=1/(4*l) := by
  field_simp
  ring

theorem factor (s c e k : ℝ) (hs : 0 < s) (he : 0 < e)
    (h : e*s ≤ c*(1+k/s)) (hc : 0 ≤ c) (hsk : k ≤ s) :
    s-k ≤ c/e := by
  apply (le_div_iff₀ he).mpr
  have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hsk)
  have h2 : (s-k)*(c*(1+k/s))=s*c-c*k^2/s := by field_simp; ring
  rw [h2] at h1
  apply le_of_mul_le_mul_left _ hs
  linarith [div_nonneg (mul_nonneg hc (sq_nonneg k)) hs.le]

#print axioms trim
#print axioms exceptional
#print axioms localFactor
#print axioms matchBound
#print axioms edgeMean
#print axioms noReturn
#print axioms sameGroup
#print axioms otherGroup
#print axioms factor

end BOC.HeightStepCost
