import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightRichard

theorem primeBlock (p x y s : ℤ) : (p*x-s)-(p*y-s)=p*(x-y) := by ring

theorem erase (p x y z : ℤ) (h : x-y=p*z) :
    (x-y)^2=p^2*z^2 := by rw [h,mul_pow]

theorem shifted (a b d m : ℝ) (h : a ≤ b+d) (hm : 0 ≤ m)
    (hd : d*m ≤ 2) (hb : b*m ≤ 1) : a*m ≤ 3 := by
  nlinarith [mul_le_mul_of_nonneg_right h hm]

theorem budget (N m L q : ℕ) (h : N+m*L ≤ m*q) :
    N+m*(L-1) ≤ m*q := by
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left m (Nat.sub_le L 1)) N) h

theorem factors (q x y a b : ℝ) (hx : 0 ≤ x)
    (hb : a ≤ b+y) (he : b*x ≤ 2) (hf : y*x ≤ q) :
    x*a ≤ 2+q := by nlinarith [mul_le_mul_of_nonneg_right hb hx]

theorem productCost (d a b t : ℝ) (hd : 0 < d) (h : a*d ≤ b*t) :
    a ≤ b*t/d := (le_div_iff₀ hd).mpr h

theorem concentration (s m c : ℝ) (h : m*c < s) : 0 < s-m*c := by linarith

theorem collapse (x y : ℕ) : (x + 2*y) % y = x % y := by
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

#print axioms primeBlock
#print axioms erase
#print axioms shifted
#print axioms budget
#print axioms factors
#print axioms productCost
#print axioms concentration
#print axioms collapse

end BOC.HeightRichard
