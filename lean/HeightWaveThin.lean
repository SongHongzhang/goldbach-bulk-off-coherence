import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightWaveThin

theorem smallWave (x y : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    -1 ≤ (x-y)/2 ∧ (x-y)/2 ≤ 1 := by constructor <;> linarith

theorem deletion (x p : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1/2) :
    0 ≤ p*(1+x) ∧ p*(1+x) ≤ 1 := by constructor <;> nlinarith

theorem quota {ι : Type} (s : Finset ι) (g : ι → ℝ) (p t : ℝ)
    (h : ∑ i ∈ s, g i = 0) :
    ∑ i ∈ s, p*(1+t*g i) = p*(s.card:ℝ) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  simp

theorem secondDifference (a b c p : ℝ) :
    ((a+p*b+p^2*c)+(a-p*b+p^2*c))/2=a+p^2*c := by ring

theorem signedEnd (a b c p : ℝ) :
    a+p^2*c ≤ a+p*b+p^2*c ∨ a+p^2*c ≤ a-p*b+p^2*c := by
  rcases le_total (p*b) 0 with h | h
  · right; linarith
  · left; linarith

theorem centerTerm (a p : ℝ) : (1-p)^2*a-a=(p^2-2*p)*a := by ring

theorem diagonal (a p : ℝ) :
    (1-p)*a^2-((1-p)*a)^2 = a^2*p*(1-p) := by ring

theorem rescale (a b d : ℝ) (hd : 0 < d) :
    a/d-b=((a-b)+(1-d)*b)/d := by
  field_simp
  ring

theorem integralStep (i j x y : ℤ) :
    (i-x)-(j-y)=(i-j)-(x-y) := by ring

#print axioms smallWave
#print axioms deletion
#print axioms quota
#print axioms secondDifference
#print axioms signedEnd
#print axioms centerTerm
#print axioms diagonal
#print axioms rescale
#print axioms integralStep

end BOC.HeightWaveThin
