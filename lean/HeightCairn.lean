import Mathlib

namespace BOC.HeightCairn

open Finset

theorem center (x y n : ℕ) (h : x+y = n) (hx : Nat.Coprime x n) :
    Nat.Coprime x y := by
  subst n
  simpa using hx

theorem bigPrime (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ∣ n)
    (h' : q ∣ n) (h0 : 0 < n) (h1 : n < p*q) : p = q := by
  by_contra e
  have c := (Nat.coprime_primes hp hq).mpr e
  exact (not_le_of_gt h1) (Nat.le_of_dvd h0 (c.mul_dvd_of_dvd_of_dvd h h'))

theorem splitWeight {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ∑ j : Bool × ι, w j.2 = 2 * ∑ i, w i := by
  simp [Fintype.sum_prod_type, two_mul]

theorem transfer (r j : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hj : j ≤ r) : b^j ≤ (b/a)^r * a^j := by
  have h := pow_le_pow_right₀ ((one_le_div ha).mpr hab) hj
  calc
    _ = (b/a)^j * a^j := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem mixedScale (t r L : ℝ) (ht : 0 < t) (hr : 0 < r) (hL : 0 < L)
    (hl : Real.log t = L) :
    t + r*(1 + Real.log (2*L) - Real.log r) =
      r*(t/r - L + 2*Real.log L + 1 + Real.log 2 + Real.log (t/r/L)) := by
  rw [Real.log_mul (by norm_num) hL.ne',Real.log_div (by positivity) hL.ne',
    Real.log_div ht.ne' hr.ne', hl]
  field_simp
  ring

theorem positiveError (r u v : ℝ) (hu : u ≤ r/4) (hv : v ≤ r/4) :
    -r+u+v ≤ -(r/2) := by linarith

#print axioms center
#print axioms bigPrime
#print axioms splitWeight
#print axioms transfer
#print axioms mixedScale
#print axioms positiveError

end BOC.HeightCairn
