import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPulseThird

theorem phaseError (x y q : ℝ) (hy : 0 < y) (hq : 0 < q) :
    (1+1/y)*x/3 - (q+1)*x/(3*q) = (q-y)*x/(3*q*y) := by
  field_simp
  ring

theorem residue (i : ℕ) : (2:ℕ)^i % 3 = 1 ∨ (2:ℕ)^i % 3 = 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem reflection (a b c d : ℝ) :
    (a-b)*(c-d)=a*c+b*d-a*d-b*c := by ring

theorem gap (m a b c : ℝ) (ha : a ≤ m/20) (hb : b ≤ m+m/20)
    (hc : m-m/20 ≤ c) : a+b-2*c ≤ -(4/5)*m := by linarith

theorem twoPeaks (a b : ℝ) :
    (a^2+b^2-2*a*b) + 4*a*b = (a+b)^2 := by ring

theorem dropMean (p b : ℝ) (hp : 0 ≤ p) (hb : p ≤ b) :
    p^2 ≤ b*p := by nlinarith

theorem quadratic (d : ℝ) (hd : 0 ≤ d) (h : d ≤ 1/50) :
    -(4/5 : ℝ)+8*d+d^2 ≤ -1/2 := by nlinarith

theorem pulseSize (a b h : ℝ) (hh : 0 < h) (hb : b^3*h=a^3) :
    b^3=a^3/h := by field_simp; linarith

theorem rankScale (q n h b a : ℝ) (hq : 0 < q) (hn : 0 < n)
    (hh : 0 < h) (hb : b^3*h=a^3) :
    (q/(600*n))^2*q*(n/(q*h))^2*b^3=q*a^3/(360000*h^3) := by
  rw [pulseSize a b h hh hb]
  field_simp
  ring

#print axioms phaseError
#print axioms residue
#print axioms reflection
#print axioms gap
#print axioms twoPeaks
#print axioms dropMean
#print axioms quadratic
#print axioms pulseSize
#print axioms rankScale

end BOC.HeightPulseThird
