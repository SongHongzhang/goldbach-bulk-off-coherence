import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightArcBand

theorem divisor {a d h k q g : ℤ} (he : d*k-a*q=h) (hk : g ∣ k)
    (hq : g ∣ q) : g ∣ h := by
  rw [← he]
  exact dvd_sub (dvd_mul_of_dvd_right hk _) (dvd_mul_of_dvd_right hq _)

theorem cancelCommon {a d h k q g : ℤ} (hg : g ≠ 0) :
    d*(g*k)-a*(g*q)=g*h ↔ d*k-a*q=h := by
  rw [show d*(g*k)-a*(g*q)=g*(d*k-a*q) by ring]
  exact mul_right_inj' hg

theorem phase (a d k q n : ℝ) (hd : d ≠ 0) (hq : q ≠ 0) :
    n*(k/q-a/d) = n*(d*k-a*q)/(d*q) := by
  field_simp

theorem adjacent (c : ℝ) : -2*(1-c)*c = 1+(2*c^2-1)-2*c := by ring

theorem telescope (first last total : ℝ) :
    total-first + last - 2*total = -total-first+last := by ring

theorem scale (d k t : ℝ) (hd : d ≠ 0) (ht : t ≠ 0) :
    k / d * (d / t) = k / t := by field_simp

theorem splitTail (A B G t : ℝ) (h : 2*(A+B) ≤ G) (u : 0 ≤ t) :
    t*(A+B) ≤ t*G/2 := by nlinarith

theorem lower (x L g e : ℝ) (hg : 0 ≤ g) (hl : 3/5 ≤ L)
    (hx : L*g - g/2 - e ≤ x) : g/10-e ≤ x := by nlinarith

theorem residual (x y a e : ℝ) (hx : -e ≤ x)
    (hy : -(1:ℝ)/4608 ≤ y) (ha : 2*(x+y)-e ≤ a)
    (he : e ≤ 1/6912) : -(1:ℝ)/1152 ≤ a := by linarith

#print axioms divisor
#print axioms cancelCommon
#print axioms phase
#print axioms adjacent
#print axioms telescope
#print axioms scale
#print axioms splitTail
#print axioms lower
#print axioms residual

end BOC.HeightArcBand
