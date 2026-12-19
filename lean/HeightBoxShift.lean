import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightBoxShift

theorem shift (a b c : ℝ) :
    a+b-2*c= -2*(c-(a+b)/2) := by ring

theorem potential (g p d v : ℝ) (h : p=g-d+v) :
    g-p=d-v := by linarith

theorem sides (s g d : ℝ) :
    s*(2*g-d)-(-s*d)=2*s*g := by ring

theorem assign (w p x : ℝ) (hp : 0<p) :
    p*(x+w/p)+(1-p)*x=x+w := by
  field_simp
  ring

theorem pairMargins (x y t : ℝ) :
    (x*y+t)+(x*(1-y)-t)=x ∧ (x*y+t)+((1-x)*y-t)=y := by
  constructor <;> ring

theorem positiveCell (x y t : ℝ) (hx : 0≤x) (hy : y≤1/2) (ht : t≤x/2) :
    0≤x*(1-y)-t := by nlinarith

theorem competition (p a b : ℝ) (hp : 0≤p) (ha : a≤1/4) (hb : b≤1/4) :
    p/2≤p*(1-a-b) := by nlinarith

theorem signal (c p s : ℝ) :
    -(2*s*(c-p))+s*c= -s*c+2*s*p := by ring

theorem tail (n m a b : ℝ) (h : 0≤n) (g : 0≤m)
    (k : a≤b) : n*a+m*a≤(n+m)*b := by nlinarith

#print axioms shift
#print axioms potential
#print axioms sides
#print axioms assign
#print axioms pairMargins
#print axioms positiveCell
#print axioms competition
#print axioms signal
#print axioms tail

end BOC.HeightBoxShift
