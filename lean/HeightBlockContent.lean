import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightBlockContent

theorem linearStep (p x y z : ℤ) :
    (p*x-z)-(p*y-z)=p*(x-y) := by ring

theorem liftOrbit (p x y z : ℤ) (h : x-y=p*z) :
    p*x-p*y=p^2*z := by rw [← mul_sub, h]; ring

theorem cyclicCancel (L a b x y : ℤ) (h : x-y=L*a) (k : y-x=L*b) :
    L*(a+b)=0 := by rw [mul_add, ← h, ← k]; ring

theorem forced (u v : ℤ) (h : u+v=0) : u-v=2*u := by linarith

theorem orderDrop (n x y : ℤ) (d : ℤ) (hx : d ∣ 2*(n-2*x))
    (hy : d ∣ 2*(n-2*y)) : d ∣ 4*(y-x) := by
  rw [show 4*(y-x)=2*(n-2*x)-2*(n-2*y) by ring]
  exact dvd_sub hx hy

theorem patch (b x y z : ℤ) :
    105*b+35*x+21*y+15*z = 35*x+3*(35*b+7*y+5*z) ∧
    105*b+35*x+21*y+15*z = 21*y+5*(21*b+7*x+3*z) ∧
    105*b+35*x+21*y+15*z = 15*z+7*(15*b+5*x+3*y) := by
  constructor
  · ring
  · constructor <;> ring

theorem singleLoss (W t : ℝ) (hW : W ≠ 0) :
    1-(W-1+t)/W=(1-t)/W := by field_simp; ring

theorem relative (u v w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    w/u-w/v=w*(v-u)/(u*v) := by field_simp

theorem degreeSum (n m q t : ℝ) (hq : 0 < q) (h : m*q ≤ n*t) :
    m ≤ n*t/q := (le_div_iff₀ hq).mpr h

theorem shiftFactor (x y : ℤ) (n : ℕ) :
    (x-y)*∑ i ∈ Finset.range n, (x^i*y^(n-1-i)) =
    x^n-y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ i ∈ Finset.range n, x^i*y^(n+1-1-i) =
        (∑ i ∈ Finset.range n, x^i*y^(n-1-i))*y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show n+1-1-i = n-1-i+1 by omega, pow_succ, mul_assoc]
    rw [e, show n+1-1-n = 0 by omega, pow_zero, mul_one, mul_add,
      ← mul_assoc, ih, pow_succ, pow_succ]
    ring

#print axioms linearStep
#print axioms liftOrbit
#print axioms cyclicCancel
#print axioms forced
#print axioms orderDrop
#print axioms patch
#print axioms singleLoss
#print axioms relative
#print axioms degreeSum
#print axioms shiftFactor

end BOC.HeightBlockContent
