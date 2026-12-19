import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightSieveFrame

theorem transfer (a b x y : ℝ) (hx : 3*x ≤ a) (hy : 3*y ≤ b) :
    2*(x+y) ≤ 2*(a+b)/3 := by linarith

theorem shiftSquare (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x-y)]

theorem removeSmall (a b c : ℝ)
    (hb : b ≤ 2*a/3) (hc : c ≤ a/30) : a*3/10 ≤ a-(b+c) := by linarith

theorem sampleTransfer (mass good obs err : ℝ) (h : mass*3/10 ≤ good)
    (he : err ≤ mass/10) (hg : good ≤ obs+err) :
    mass/5 ≤ obs := by linarith

theorem spacing (a b c d : ℤ) (h : a*d ≠ c*b) :
    1 ≤ (a*d-c*b)^2 := by
  have hz : a*d-c*b ≠ 0 := sub_ne_zero.mpr h
  rcases lt_or_gt_of_ne hz with h1|h1
  · have h2 : a*d-c*b ≤ -1 := by omega
    nlinarith
  · have h2 : 1 ≤ a*d-c*b := by omega
    nlinarith

theorem reflect (a b : ℝ) : (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) := by ring

theorem upperWeight (x K H w : ℝ)
    (hx : x ≤ w/H) (hK : 0 ≤ K) :
    K*x ≤ K*w/H := by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hx hK

theorem lowerPeak (M y z : ℝ) (hM : 0 ≤ M) (h : M/2 ≤ y)
    (he : M/50 ≥ y-z) : (M/3)^2 ≤ z^2 := by
  have hz : M/3 ≤ z := by linarith
  nlinarith

theorem growth (n H Y : ℝ) (hh : H ≠ 0) (hy : Y ≠ 0) :
    (n/H)^2/(Y*(n/H)) = n/Y/H := by
  by_cases hn : n = 0
  · simp [hn]
  · field_simp

#print axioms transfer
#print axioms shiftSquare
#print axioms removeSmall
#print axioms sampleTransfer
#print axioms spacing
#print axioms reflect
#print axioms upperWeight
#print axioms lowerPeak
#print axioms growth

end BOC.HeightSieveFrame
