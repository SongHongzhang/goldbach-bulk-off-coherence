import Mathlib

namespace BOC.HeightIiwi

theorem harmonic (z : ℂ) (j l : ℕ) :
    (z^j + (z^j)⁻¹) * (z^l + (z^l)⁻¹) =
    z^(j+l) + (z^(j+l))⁻¹ + z^j / z^l + z^l / z^j := by
  rw [pow_add, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem lower (t : ℝ) (h : -1 ≤ t) :
    -1 ≤ 4*t^3-3*t := by
  nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (sq_nonneg (2*t-1))]

theorem upper (t : ℝ) (h : t ≤ 1) :
    4*t^3-3*t ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (sq_nonneg (2*t+1))]

theorem cubic (y : ℝ) :
    546*y^3-240*y^5+32*y^7 =
    y*(365-27*(4*((5-2*y^2)/3)^3-3*((5-2*y^2)/3))) := by ring

theorem interval (x : ℝ) (a : 1 ≤ x^2) (b : x^2 ≤ 4) :
    338 ≤ 546*x^2-240*x^4+32*x^6 ∧ 546*x^2-240*x^4+32*x^6 ≤ 392 := by
  have h := lower ((5-2*x^2)/3) (by linarith)
  have g := upper ((5-2*x^2)/3) (by linarith)
  constructor <;> linarith

theorem gap (s : ℝ) (hs : 225/192 ≤ s) : 3*s ≤ 338*s-392 := by linarith

theorem test {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (C : ℝ)
    (hg : ∀ i ∈ s, |g i| ≤ C) :
    |∑ i ∈ s, f i * g i| ≤ C * ∑ i ∈ s, |f i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hg i hi) (abs_nonneg _)

#print axioms harmonic
#print axioms lower
#print axioms upper
#print axioms cubic
#print axioms interval
#print axioms gap
#print axioms test

end BOC.HeightIiwi
