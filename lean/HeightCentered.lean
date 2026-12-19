import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightCentered

theorem shiftToCenter (r s h : ℤ) (hs : s = 2*h) :
    r - 2*s = (r - 5*h) + h ∧ r - 3*s = (r - 5*h) - h := by omega

theorem reflect (r h n : ℤ) (U : ℤ → ℤ) :
    U (n-(r+h)) - U (n-(r-h)) = -(U (n-r+h) - U (n-r-h)) := by
  rw [show n-(r+h)=n-r-h by omega, show n-(r-h)=n-r+h by omega]
  ring

theorem cancelOrbit (x y z t : ℤ) :
    (x-y)*(z+t)+(y-x)*(t+z) = 0 := by ring

theorem orthogonal {I : Type} [Fintype I] (e : I ≃ I)
    (p m : I → ℤ) (hp : ∀ i, p (e i) = -p i) (hm : ∀ i, m (e i) = m i) :
    ∑ i, p i * m i = 0 := by
  have hx := Equiv.sum_comp e (fun i => p i * m i)
  simp only [hp, hm, neg_mul, Finset.sum_neg_distrib] at hx
  omega

theorem sameFactor (d e j u v : ℝ) (hd : 0 < d)
    (hj : 0 < j) (hu : u * d = j) (hv : v * e = j) :
    u / v = e / d := by
  have h : v ≠ 0 := by intro h; rw [h,zero_mul] at hv; linarith
  apply (div_eq_div_iff h hd.ne').mpr
  rw [hu,mul_comm, hv]

theorem skew (a b x y : ℤ) (h : a=b) : a - x + y - b = y-x := by omega

theorem eigenCoords (a b : ℤ) :
    ((-b,-a) = (a,b) ↔ b = -a) ∧ ((-b,-a) = (-a,-b) ↔ b=a) := by
  simp only [Prod.mk.injEq]
  omega

theorem volumeScale (x y z : ℝ) (h : x = y/2+z) :
    2*x-y = 2*z := by linarith

theorem budget (d c j r : ℝ) (hc : 0 < c)
    (h : d = -j/c + r) (hd : d ≤ 1/(2304*c)) (hr : r ≥ -1/(2304*c)) :
    -(1/1152 : ℝ) ≤ j := by
  rw [h] at hd
  field_simp at hd hr
  linarith

#print axioms shiftToCenter
#print axioms reflect
#print axioms cancelOrbit
#print axioms orthogonal
#print axioms sameFactor
#print axioms skew
#print axioms eigenCoords
#print axioms volumeScale
#print axioms budget

end BOC.HeightCentered
