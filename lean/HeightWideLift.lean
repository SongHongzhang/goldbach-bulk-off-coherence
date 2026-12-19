import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightWideLift

theorem uncovered (L d r : ℕ) (hr : 2*r < d) (hl : d ≤ L) :
    r * (L / d + 1) < L := by
  have h1 : 2*r*(L/d) ≤ L := (Nat.mul_le_mul_right _ hr.le).trans
    (Nat.mul_div_le L d)
  nlinarith

theorem slicing (g : ℕ) : 4 * (3*(42*g) + 5) + 4 ≤ 3*(200*g+100) := by
  omega

theorem digitBound (g : ℕ) (h : 1 ≤ g) :
    42*g + 1 ≤ 60*g ∧ 60*g ≤ 200*g+100 := by omega

theorem shrink (H u : ℝ) (hh : 1 ≤ H) (hs : u ≤ H) :
    u / H^2 ≤ 1/H := by
  have hp : 0 < H := by linarith
  field_simp
  exact hs

theorem absorption (v a b : ℝ) (h : v ≤ a+b) (hb : 2*b ≤ v) :
    v ≤ 2*a := by linarith

theorem orderBound (x y z : ℝ) (hx : 0 ≤ x) (hy : y ≤ z)
    (h : 0 ≤ y) : x*y*y ≤ x*z*z := by
  have h1 := mul_le_mul_of_nonneg_left hy hx
  exact (mul_le_mul_of_nonneg_right h1 h).trans
    (mul_le_mul_of_nonneg_left hy (by nlinarith))

theorem marker (x y z t : ℤ) (h3 : x % 3 = (35*t)%3) (h5 : y % 5 = (21*t)%5)
    (h7 : z % 7 = (15*t)%7) :
    (35*x + 21*y + 15*z) % 105 = t % 105 := by omega

theorem normalize (x : ℤ) : (35^2 + 21^2 + 15^2)*x - 18*105*x = x := by ring

#print axioms uncovered
#print axioms slicing
#print axioms digitBound
#print axioms shrink
#print axioms absorption
#print axioms orderBound
#print axioms marker
#print axioms normalize

end BOC.HeightWideLift
