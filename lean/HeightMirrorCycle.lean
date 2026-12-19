import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightMirrorCycle

theorem iterateWeight (w v : ℕ → ℝ) (h : ∀ i, v (i+1) = -w i * v i) (j : ℕ) :
    v j = (-1)^j * (∏ i ∈ Finset.range j, w i) * v 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [h, ih, pow_succ, Finset.prod_range_succ]
    ring

theorem cycleRoot (r x : ℝ) (m : ℕ) (hx : x ≠ 0)
    (h : x=(-1)^m*r*x) : 1-(-1)^m*r=0 := by
  apply (mul_eq_zero.mp (show (1-(-1)^m*r)*x=0 by linarith)).resolve_right hx

theorem floorCount (b r a : ℤ) :
    (r+1)*a+(b-1-r)*(a-1)=b*a+r+1-b := by ring

theorem diffSquare (a b d : ℤ) :
    (a-d)^2-(b-d)^2=a^2-b^2-2*d*(a-b) := by ring

theorem secondMoment {ι : Type} (s : Finset ι) (a b : ι → ℤ) (d : ℤ) :
    ∑ i ∈ s, ((a i-d)^2-(b i-d)^2) =
    (∑ i ∈ s, ((a i)^2-(b i)^2))-2*d*(∑ i ∈ s, (a i-b i)) := by
  simp_rw [diffSquare]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

theorem ratioExpansion (x : ℤ) : (x-1)^2 = x*(x-2)+1 := by ring

theorem extreme (d b : ℤ) (hb : 0 < b) (hd : b ∣ d)
    (h : -b ≤ d) (k : d ≤ b) : d = -b ∨ d = 0 ∨ d = b := by
  obtain ⟨a,rfl⟩ := hd
  have l : -1 ≤ a := by nlinarith
  have u : a ≤ 1 := by nlinarith
  rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with ha|ha|ha <;> simp [ha]

theorem weightedCount (w s : ℝ) (hs : 2*s ≤ w) : (w/(4*s)+1)*(2*s) ≤ 3*w/2 := by
  by_cases h : s=0
  · rw [h] at hs ⊢
    simp
    linarith
  have e : (w/(4*s)+1)*(2*s)=w/2+2*s := by field_simp; ring
  rw [e]
  linarith

#print axioms iterateWeight
#print axioms cycleRoot
#print axioms floorCount
#print axioms diffSquare
#print axioms secondMoment
#print axioms ratioExpansion
#print axioms extreme
#print axioms weightedCount

end BOC.HeightMirrorCycle
