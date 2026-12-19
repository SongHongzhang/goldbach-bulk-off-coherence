import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightOlivePipit

theorem ordinary (p : ℝ) :
    (1-1/(p-1))*(1+1/(p-1))^2=(1+1/(p-1))*(1-(1/(p-1))^2) := by ring

theorem modified (p : ℝ) (hp : 2 < p) :
    (1+1/(p-2))*(1-1/(p-1)^2) = 1+1/(p-1) := by
  have : 0 < p-2 := by linarith
  have : 0 < p-1 := by linarith
  field_simp
  ring

theorem remainder (a m k x y : ℝ) :
    1+m*(x+y)+k*x*y=(1+a*x*y)+(m*(x+y)+(k-a)*x*y) := by ring

theorem projection {ι : Type*} (s : Finset ι) (f w : ι → ℝ) (m : ℝ)
    (hf : ∑ i ∈ s, w i*f i=1) (hw : ∑ i ∈ s, w i=m) (hm : 0 < m) :
    ∑ i ∈ s, w i*(f i-1/m)^2=(∑ i ∈ s, w i*(f i)^2)-1/m := by
  calc
    _ = ∑ i ∈ s, (w i*f i^2-(2/m)*(w i*f i)+(1/m^2)*w i) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, hw]
      field_simp
      ring

theorem reciprocal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    1/a-1/b=(b-a)/(a*b) := by field_simp

theorem excess (k g e : ℝ) (he : 0 ≤ e) (h : k=1/g+e) :
    1/g ≤ k := by linarith

#print axioms ordinary
#print axioms modified
#print axioms remainder
#print axioms projection
#print axioms reciprocal
#print axioms excess

end BOC.HeightOlivePipit
