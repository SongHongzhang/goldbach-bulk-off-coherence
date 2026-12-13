import Cube

open Finset BOC.Cube

namespace BOC.Absolute

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized sieve has value one if all local tests pass. -/
theorem pass (p : ι → ℝ) (c : Finset ι → ℝ)
    (h : (∑ a, c a * BOC.Cube.norm p a) ≠ 0) :
    (poly p c (fun _ => false) / (∑ a, c a * BOC.Cube.norm p a)) ^ 2 = 1 := by
  have he : poly p c (fun _ => false) = ∑ a, c a * BOC.Cube.norm p a := by
    simp [poly, wave, bit, psi, BOC.Cube.norm, prod_ite_mem]
  rw [he, div_self h, one_pow]

/-- Exact mean square for any truncation to a family of subsets. -/
theorem average (p : ι → ℝ) (hp : ∀ i, 1 < p i) (c : Finset ι → ℝ)
    (hc : ∀ a, c a ^ 2 = c a) :
    let G := ∑ a, c a * BOC.Cube.norm p a
    (∑ x, prob p x * (poly p c x / G) ^ 2) = 1 / G := by
  intro G
  simp_rw [div_pow, ← mul_div_assoc]
  rw [← sum_div, diagonal p hp]
  simp_rw [hc]
  change G / G ^ 2 = 1 / G
  by_cases h : G = 0
  · simp [h]
  field_simp

/-- Translations by a small logarithm annihilate the constant part. -/
theorem shift (t v : ℝ) :
    |max t 0 - max (t - v) 0| ≤ |v| := by
  rw [abs_le]
  have h₁ := le_abs_self v
  have h₂ := neg_le_abs v
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

/-- A concrete pair of exponents and a spare exponent for common divisors. -/
theorem margin :
    Real.sqrt 2 * (51/50) + 1/25 < 3/2 ∧ (1:ℝ)/40 < 1/25 := by
  have h : Real.sqrt 2 < 10/7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

end BOC.Absolute

#print axioms BOC.Absolute.pass
#print axioms BOC.Absolute.average
#print axioms BOC.Absolute.shift
#print axioms BOC.Absolute.margin
