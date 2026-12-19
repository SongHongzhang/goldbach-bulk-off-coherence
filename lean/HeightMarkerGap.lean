import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightMarkerGap

def nz (x : ℤ) : ℤ := if x % 3 = 0 then 0 else 1
def rep (x : ℤ) : ℤ := if x % 3 = 2 then -1 else x % 3

theorem corr (x y : ℤ) :
    nz (x+y) - nz (x-y) = rep x * rep y := by
  unfold nz rep
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases hx with h|h|h <;> rcases hy with k|k|k <;>
    rw [h,k] <;> norm_num <;> split_ifs <;> omega

theorem oddRep (x : ℤ) : rep (-x) = -rep x := by
  unfold rep
  split_ifs <;> omega

theorem shift (x : ℤ) : rep (35*x) = -rep x := by
  unfold rep
  split_ifs <;> omega

theorem liftSign (e x y : ℤ) (h : e=1 ∨ e= -1) :
    rep (e*x)*rep (e*y) = rep x*rep y := by
  rcases h with rfl|rfl
  · simp
  · simp only [neg_one_mul, oddRep, neg_mul_neg]

theorem overlap (u v : ℤ) (hu : u%5=1 ∨ u%5=4)
    (hv : v%5=1 ∨ v%5=4) (h : (u+v)%5=2) :
    u%5=1 ∧ v%5=1 := by omega

theorem reverseCorr (a b : ℝ) : a*(-a)+b*(-b) = -(a^2+b^2) := by ring

theorem block (a : ℝ) : a*a + 0 + 0 + 0 + 0 = a^2 := by ring

theorem many (s k L : ℝ) (h : s ≤ k+(L-k)/2) (hs : 3*L/4 ≤ s) :
    L/2 ≤ k := by linarith

theorem injection (a b c d : ℕ) (h : b ≤ a) (k : d ≤ c)
    (total : a+c=b+d) : a=b ∧ c=d := by omega

#print axioms corr
#print axioms oddRep
#print axioms shift
#print axioms liftSign
#print axioms overlap
#print axioms reverseCorr
#print axioms block
#print axioms many
#print axioms injection

end BOC.HeightMarkerGap
