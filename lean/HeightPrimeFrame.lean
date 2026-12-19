import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPrimeFrame

theorem slice (d a b q t : ℝ) :
    (d*a-b*q) - q*(d*t-b) = d*(a-q*t) := by ring

theorem progression (d a b q j : ℤ) :
    d*(a+j*b)-b*(q+j*d) = d*a-b*q := by ring

theorem forbidden (d b u v a q : ℤ) (h : d*u+b*v=1) :
    a - b*(q*u+a*v) = u*(d*a-b*q) ∧
    q - d*(q*u+a*v) = -v*(d*a-b*q) := by
  constructor
  · nlinarith [congrArg (fun x => a*x) h]
  · nlinarith [congrArg (fun x => q*x) h]

theorem normalizedArea (y w e d : ℝ) :
    d*e*((y+w)^2-y^2) = 2*d*e*w*(y+w/2) := by ring

theorem spread (p q d e x : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h : 2*x*(p*q*d*e) < 1)
    (t : ℝ) (ht : 1 ≤ t*(p*q*d*e)) : 2*x < t := by
  by_contra! h'
  exact (not_le_of_gt h) (ht.trans (mul_le_mul_of_nonneg_right h'
    (mul_nonneg (mul_nonneg (mul_nonneg hp hq) hd) he)))

theorem sieveMass (s G : ℝ) (hg : 0 < G) (h : s*G^2 ≤ G) :
    s ≤ 1/G := by
  apply (le_div_iff₀ hg).mpr
  exact le_of_mul_le_mul_right (by nlinarith) hg

theorem projection (x b u : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (h : x^2 ≤ b*(u*x)) : x ≤ b*u := by
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0]
    exact mul_nonneg hb hu
  exact le_of_mul_le_mul_right (by nlinarith) h0

theorem residual (a z r big small err eta : ℝ)
    (hs : 0 ≤ small) (hz : 0 ≤ z) (hb : small ≤ eta)
    (h : a=z*(big-small)+r+err) :
    z*big+r+err-z*eta ≤ a ∧ a ≤ z*big+r+err := by
  constructor <;> nlinarith

#print axioms slice
#print axioms progression
#print axioms forbidden
#print axioms normalizedArea
#print axioms spread
#print axioms sieveMass
#print axioms projection
#print axioms residual

end BOC.HeightPrimeFrame
