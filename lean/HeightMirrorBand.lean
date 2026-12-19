import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightMirrorBand

theorem phaseError (x y d : ℝ) (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) :
    (1+1/y)/d-(x+1)/(d*x) = (x-y)/(d*x*y) := by field_simp; ring

theorem stepPeriod (s d a q : ℤ) (h : s=2+2*d*a) :
    s*(q+1)=2*q+2*d*a*q+s := by rw [h]; ring

theorem localPair (p : ℝ) (hp : 1 < p) :
    p*(p-2)/(p-1)^2+p/(p-1)^2/p=1 := by
  have h : 0 < p-1 := by linarith
  have h' : 0 < p := by linarith
  field_simp
  ring

theorem peak (p : ℝ) (hp : 1 < p) :
    p*(p-2)/(p-1)^2+p/(p-1)^2=p/(p-1) := by
  have h : 0 < p-1 := by linarith
  field_simp
  ring

theorem folded {ι : Type} (s : Finset ι) (u : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, (u i-c)^2) =
    (∑ i ∈ s, (u i)^2)-2*c*(∑ i ∈ s, u i)+(∑ _i ∈ s, c^2) := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem phasePerturb (b a f g : ℝ) :
    b*f-a*g=(b-a)*g+b*(f-g) := by ring

theorem scale (q n v x : ℝ) (hq : 0 < q) (hn : 0 < n) (hv : 0 < v)
    (hx : x=n/(q*v)) : (q/(600*n))^2*x^2*q=q/(360000*v^2) := by
  rw [hx]
  field_simp
  ring

theorem energy (r c x y : ℝ)
    (hx : x ≤ -c*r) (hy : y ≤ c*r/2) : x+y ≤ -c*r/2 := by linarith

theorem transfer (r s t : ℝ) (h : t ≤ r+s) (u : r ≤ 1/1000) (v : s ≤ 1/1000) :
    8*t+t^2 ≤ 1/50 ∨ t < 0 := by
  by_cases ht : t < 0
  · exact Or.inr ht
  left
  have ht' : t ≤ 1/500 := by linarith
  nlinarith

#print axioms phaseError
#print axioms stepPeriod
#print axioms localPair
#print axioms peak
#print axioms folded
#print axioms phasePerturb
#print axioms scale
#print axioms energy
#print axioms transfer

end BOC.HeightMirrorBand
