import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightOddWave

theorem oddDifference (a b : ℝ) : (-b)-(-a)=a-b := by ring

theorem evenDifference (a b : ℝ) : b-a= -(a-b) := by ring

theorem doubleAngle (x : ℝ) :
    2*(1-x)*x = -(1-x)+(1-(2*x^2-1))-(1-x) := by ring

theorem telescope (b : ℕ → ℝ) (l : ℕ) :
    ∑ i ∈ Finset.range l, (b (i+1)-2*b i) =
    b l-b 0-∑ i ∈ Finset.range l, b i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem oddBound (u b t s : ℝ) (hu : u ≤ 2*t) (hb : 0 ≤ b) :
    u-b-s ≤ 2*t-s := by linarith

theorem band (r e x : ℝ) (he : 0 ≤ e) (hx : e ≤ r/2) (h : x ≥ r-e) :
    r^2/4 ≤ x^2 := by nlinarith

theorem localDensity (p : ℝ) (hp : 2 < p) :
    (p-2)/(p-1) = (1-1/p)*(1-1/(p-1)^2) := by
  have h : 0 < p-1 := by linarith
  have h' : 0 < p := by linarith
  field_simp
  ring

theorem tailSquare (m u : ℝ) :
    m^2*u-2*m^2+m^2=m^2*(u-1) := by ring

theorem linearSplit (a b c d : ℝ) : a*b-c*d=(a-c)*b+c*(b-d) := by ring

theorem transfer (z z' t e : ℝ) (h : z ≤ -t) (h' : z'-z ≤ e) (he : 2*e ≤ t) :
    z' ≤ -t/2 := by linarith

#print axioms oddDifference
#print axioms evenDifference
#print axioms doubleAngle
#print axioms telescope
#print axioms oddBound
#print axioms band
#print axioms localDensity
#print axioms tailSquare
#print axioms linearSplit
#print axioms transfer

end BOC.HeightOddWave
