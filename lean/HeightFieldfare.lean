import Mathlib
namespace BOC.HeightFieldfare
open Finset

theorem staysRough (p y s : ℕ) (h : p ∣ s) (u : s ≤ y) (e : ¬p ∣ y) :
    ¬p ∣ y-s := by
  intro g
  apply e
  simpa [Nat.sub_add_cancel u] using Nat.dvd_add g h

theorem doubleEnd (P L m n : ℕ) (hp : n < 2*P) (hl : n < 2*L)
    (h : P+L=m) (u : m ≤ n) : False := by omega

theorem flip (x y : ℝ) (k : ℕ) :
    (x^k+y)-(-x^k+y)=2*x^k := by ring

theorem missPair (p : ℝ) (hp : 2 ≤ p) :
    |(1-2/p)-(1-1/p)^2|=1/p^2 := by
  have g : 0 < p := by linarith
  rw [show 1-2/p-(1-1/p)^2= -(1/p^2) by field_simp; ring, abs_neg, abs_of_pos (by positivity)]

theorem hitPair (p : ℝ) (hp : 2 ≤ p) :
    |1/p-(1/p)*(1-1/p)|=1/p^2 := by
  have g : 0 < p := by linarith
  rw [show 1/p-(1/p)*(1-1/p)=1/p^2 by field_simp; ring, abs_of_pos (by positivity)]

theorem mean (x z : ℝ) :
    (1-z)*(1-2*x)+z*(1-3*x)=(1-2*x)-z*x := by ring

theorem inversion (m j k : ℕ) :
    m.choose j * (m-j).choose k = m.choose (j+k) * (j+k).choose j := by
  rw [Nat.choose_mul (Nat.le_add_right j k), Nat.add_sub_cancel_left]

theorem countVariance (n x u e : ℝ) (h : x ≤ n+n*(n-1)*(u^2+e))
    (hn : 0 ≤ n) (he : 0 ≤ e) :
    x-(n*u)^2 ≤ n+n^2*e := by
  nlinarith [mul_nonneg hn he, mul_nonneg hn (sq_nonneg u)]

theorem momentLeft (x y z : ℝ) (hx : 0 < x) (hy : x ≤ 1) (hz : y ≤ z) :
    x^z ≤ x^y := Real.rpow_le_rpow_of_exponent_ge hx hy hz

#print axioms staysRough
#print axioms doubleEnd
#print axioms flip
#print axioms missPair
#print axioms hitPair
#print axioms mean
#print axioms inversion
#print axioms countVariance
#print axioms momentLeft
end BOC.HeightFieldfare
