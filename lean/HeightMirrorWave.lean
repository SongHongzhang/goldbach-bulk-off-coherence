import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightMirrorWave

theorem cycle (j : ℕ) :
    2^j % 17 = 1 ∨ 2^j % 17 = 2 ∨ 2^j % 17 = 4 ∨ 2^j % 17 = 8 ∨
    2^j % 17 = 16 ∨ 2^j % 17 = 15 ∨ 2^j % 17 = 13 ∨ 2^j % 17 = 9 := by
  induction j with
  | zero => exact Or.inl (by decide)
  | succ j ih => rw [pow_succ]; omega

theorem nonhit (j : ℕ) :
    2^j % 17 ≠ 3 ∧ 2^j % 17 ≠ 14 ∧ 2^j % 17 ≠ 0 := by
  have := cycle j
  omega

theorem oneHit (h k : ℤ) (hh : h%17 ≠ 0) (hk : k%17 ≠ 0)
    (hit : (k-h)%17=3 ∨ (k-h)%17=14) :
    (k+h)%17 ≠ 3 ∧ (k+h)%17 ≠ 14 := by omega

theorem noZero (h k : ℤ) (hh : (2*h)%17 ≠ 3 ∧ (2*h)%17 ≠ 14)
    (hit : (k-h)%17=3 ∨ (k-h)%17=14) : (k+h)%17 ≠ 0 := by omega

theorem witness (h k : ℤ) (hh : h%17=1) (hk : k%17=4) :
    (k-h)%17=3 ∧ (k+h)%17=5 := by omega

theorem amplify (a b t : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht : 1/2 ≤ t) : 1/4 ≤ (a*t)*(b*t) := by
  have h1 : 1/2 ≤ a*t := by nlinarith
  have h2 : 1/2 ≤ b*t := by nlinarith
  nlinarith

theorem signSwitch (x z : ℝ) :
    ((x+z)^2-(x-z)^2)/2 = 2*x*z := by ring

theorem smallRemainder (a b t : ℝ) (hb : b*t ≤ a) :
    a*t^2 ≤ 2*a*t^2-b*t^3 := by
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg t)]

#print axioms cycle
#print axioms nonhit
#print axioms oneHit
#print axioms noZero
#print axioms witness
#print axioms amplify
#print axioms signSwitch
#print axioms smallRemainder

end BOC.HeightMirrorWave
