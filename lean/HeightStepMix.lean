import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepMix

theorem repair (d p q r : ℕ) (h : d ≤ p+q) (e : q ≤ r) :
    d-p ≤ r := by omega

theorem adjusted (d p c m r E : ℝ) (hp : p=2*c+r) :
    (4*d+8*m*(d-2*c)-(E+8*m*(d-p)))/8 = m*r-(E-4*d)/8 := by
  rw [hp]
  ring

theorem ample (R B x : ℝ) (h : -(1:ℝ)/9216 ≤ B) (k : B-x ≤ R)
    (b : x ≤ 1/9216) : -(1:ℝ)/4608 ≤ R := by linarith

theorem heavy (r s f q d a e : ℝ)
    (h : q=d-r-s) (u : 2*r+q+f ≤ e) (k : s ≤ 7*a)
    (hf : 0 ≤ f) : f+2*(r+s) ≤ 2*(e-d)+28*a := by linarith

theorem heavyEmpty (r s d a e : ℝ)
    (h : d ≤ r+s) (u : 2*r ≤ e) (k : s ≤ 7*a)
    (hr : 0 ≤ r) (hs : 0 ≤ s) : d ≤ 2*(e-d)+28*a := by linarith

theorem block (x y z : ℤ) :
    ((x+(y-z))-(y-z), y+(y-z), z)=(x,2*y-z,z) := by
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

theorem eigenspace (x y : ℤ) : (x,2*y-y,y)=(x,y,y) := by
  rw [show 2*y-y=y by ring]

theorem spectrum (N t w e : ℝ)
    (h : 4*(t-w)+(3*N-t-w) ≤ e) :
    3*N+3*t-5*w ≤ e := by linarith

theorem gap (t w e f a : ℝ) (h : 3*t-5*w ≤ 2*t+f)
    (k : w ≤ 2*e+84*a) : t ≤ f+10*e+420*a := by linarith

theorem budget (t a f e : ℝ) (h : t ≤ f+10*e+420*a)
    (hf : f ≤ e) : (t-420*a)/11 ≤ e := by linarith

#print axioms repair
#print axioms adjusted
#print axioms ample
#print axioms heavy
#print axioms heavyEmpty
#print axioms block
#print axioms eigenspace
#print axioms spectrum
#print axioms gap
#print axioms budget

end BOC.HeightStepMix
