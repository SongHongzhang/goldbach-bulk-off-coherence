import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPoleLift

theorem hole (p q k l : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hne : p ≠ q) (h : p*k = q*l)
    (prime : ∀ d : ℤ, 2 ≤ d → d ∣ p*k → d = p*k) : False := by
  have a := prime p hp (dvd_mul_right p k)
  have b := prime q hq (by rw [h]; exact dvd_mul_right q l)
  exact hne (a.trans b.symm)

theorem orbit (a b m n : ℕ) (hm : Nat.Coprime a m)
    (hn : n*m = b) : Nat.Coprime (a+b) m := by
  subst b
  change Nat.gcd (a+n*m) m = 1
  rw [Nat.gcd_add_mul_right_left]
  exact hm

theorem countRoots (m d S T : ℕ) (hS : 2*T ≤ S) (hT : m*d < T)
    (hs : S ≤ m*d+T) : False := by omega

theorem quotientOrder (d e p : ℕ) (hd : d ≤ e) (he : e*e+1 < p)
    (h : p-1 ≤ d*d) : False := by
  have hmul := Nat.mul_le_mul hd hd
  omega

theorem multiplier (v u w z t : ℝ)
    (a : v*t = w) (b : v*z = w*u) (hw : w ≠ 0) :
    z = t*u := by
  have hv : v ≠ 0 := by
    intro h
    rw [h,zero_mul] at a
    exact hw a.symm
  apply mul_left_cancel₀ hv
  rw [b,← mul_assoc,a]

theorem twoLayers (a b c : ℤ) (p : ℤ)
    (h : p ∣ a*b) (k : p ∣ a*b+c) : p ∣ c := by
  simpa using dvd_sub k h

theorem powers (t v : ℤ) :
    (t+v)^3 - t^3 - v^3 = 3*t*v*(t+v) := by ring

#print axioms hole
#print axioms orbit
#print axioms countRoots
#print axioms quotientOrder
#print axioms multiplier
#print axioms twoLayers
#print axioms powers

end BOC.HeightPoleLift
