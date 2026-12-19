import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPrimeFold

theorem goodClass (p : ℝ) (hp : 1 < p) :
    (p/(p-1))*((p-2)/(p-1))=p*(p-2)/(p-1)^2 := by
  have h : 0 < p-1 := by linarith
  field_simp

theorem localMean (p : ℝ) (hp : 1 < p) :
    (p/(p-1)+(p-1)*(p*(p-2)/(p-1)^2))/p=1 := by
  have h : 0 < p-1 := by linarith
  have h' : 0 < p := by linarith
  field_simp
  ring

theorem tailMean (p : ℝ) (hp : 1 < p) :
    (p/(p-1)+(p-1))/p=1+1/(p*(p-1)) := by
  have h : 0 < p-1 := by linarith
  have h' : 0 < p := by linarith
  field_simp
  ring

theorem change (x y l m b : ℤ) :
    y-x=l*(m*b-1) ↔ y-(x-l)=l*m*b := by constructor <;> intro h <;> linarith

theorem centered (a m r t e : ℝ) :
    a-2*m*(m-e)*r+m^2*r+t=a-m^2*r+t+2*m*e*r := by ring

theorem variance (a m r : ℝ) :
    a+r*m^2-2*m+1=a+(r-1)*m^2+(m-1)^2 := by ring

theorem tailCoeff (p : ℝ) (hp : 1 < p) :
    1/(p-1) ≤ p/(p-1)^2 := by
  have h : 0 < p-1 := by linarith
  field_simp
  linarith

theorem meanCoeff (p : ℝ) (hp : 1 < p) :
    (p/(p-1))^2 = 1+(2*p-1)/(p-1)^2 := by
  have h : 0 < p-1 := by linarith
  field_simp
  ring

theorem diagonal (n q m h : ℝ) (hn : 0 < n) (hq : 0 < q) :
    q/n^2*(h*(m*n))=h*m/(n/q) := by
  field_simp

theorem orthogonal (a b m : ℝ) :
    (a-m)^2+(b-m)^2=2*((a+b)/2-m)^2+(a-b)^2/2 := by ring

#print axioms goodClass
#print axioms localMean
#print axioms tailMean
#print axioms change
#print axioms centered
#print axioms variance
#print axioms tailCoeff
#print axioms meanCoeff
#print axioms diagonal
#print axioms orthogonal

end BOC.HeightPrimeFold
