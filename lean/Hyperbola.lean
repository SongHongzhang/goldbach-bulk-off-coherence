import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace BOC.Hyperbola

/-- Change to the complementary divisor without a squarefreeness assumption. -/
theorem complement (a d : ℕ) :
    μ (a * d) * μ d = (μ (a * d))^2 * μ a := by
  by_cases h : Squarefree (a*d)
  · obtain ⟨hc, _, hd⟩ := Nat.squarefree_mul_iff.mp h
    rw [moebius_sq_eq_one_of_squarefree h, isMultiplicative_moebius.map_mul_of_coprime hc,
      mul_assoc, ← sq, moebius_sq_eq_one_of_squarefree hd, one_mul, mul_one]
  · simp [moebius_eq_zero_of_not_squarefree h]

theorem changeCut {a b d e t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    t < d * e ↔ t * (a*b) < (a*d)*(b*e) := by
  rw [show a*d*(b*e) = d*e*(a*b) by ring]
  exact (mul_lt_mul_iff_left₀ (mul_pos ha hb)).symm

/-- Given bounds on both small divisors, bound the product and either complement. -/
theorem sizes {a b d e t m z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hx : a*d ≤ m) (hy : b*e ≤ m)
    (hdz : d ≤ z) (hez : e ≤ z) (ht : t ≤ d*e) :
    t * (a*b) ≤ m^2 ∧ t * a ≤ m*z ∧ t*b ≤ m*z := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ d*e*(a*b) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = a*d*(b*e) := by ring
      _ ≤ m*m := mul_le_mul hx hy (by positivity) ((mul_nonneg ha hd).trans hx)
      _ = m^2 := by ring
  · calc
      _ ≤ d*e*a := mul_le_mul_of_nonneg_right ht ha
      _ = a*d*e := by ring
      _ ≤ _ := mul_le_mul hx hez he ((mul_nonneg ha hd).trans hx)
  · calc
      _ ≤ d*e*b := mul_le_mul_of_nonneg_right ht hb
      _ = b*e*d := by ring
      _ ≤ _ := mul_le_mul hy hdz hd ((mul_nonneg hb he).trans hy)

/-- On a single side of the maximum, a quadratic band has small diameter. -/
theorem band {x y m w : ℝ} (h : x ≤ y) (hy : 2*y ≤ m)
    (hb : y*(m-y) - x*(m-x) ≤ w) : (y-x)^2 ≤ w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]

/-- Logarithmic exponents in the two trilinear terms, before smoothing losses. -/
theorem budget {k p r : ℝ} (hk : 37/38 < k)
    (hp : p ≤ 2-k) (hr : r ≤ 3/2-k) :
    1/2 + 7/20*(2*p-1) + r/4 < 1 ∧
    1/2 + 3/8*(2*p-1) + (p-1+r)/8 < 1 := by
  constructor <;> linarith

end BOC.Hyperbola

#print axioms BOC.Hyperbola.complement
#print axioms BOC.Hyperbola.changeCut
#print axioms BOC.Hyperbola.sizes
#print axioms BOC.Hyperbola.band
#print axioms BOC.Hyperbola.budget
