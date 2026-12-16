import Mathlib

namespace BOC.AxisStair
open Finset

theorem second {c : ℝ} (hc : c = 0 ∨ c = 1) (L k : ℝ) :
    (k-L*c)^2-L*(k-L*c) = L*(2*L*c-k)+k^2-2*L*c*k := by
  rcases hc with hc|hc <;> rw [hc] <;> ring

theorem valuation (k j : ℕ) :
    2*k - min (2*k) (2*j+1) = if j < k then 2*(k-j)-1 else 0 := by
  split <;> omega

theorem splitUnit (e : ℕ) :
    (2:ℝ)⁻¹ ^ (e+1)+(2:ℝ)⁻¹ ^ (e+1) = (2:ℝ)⁻¹ ^ e := by rw [pow_succ]; ring

theorem center (e r : ℤ) :
    (2:ℝ)^(-(e-(e+r))) = 2^r := by rw [show -(e-(e+r))=r by ring]

theorem geometric (k : ℕ) :
    (∑ i ∈ range k, 6*((1:ℝ)/4)^(i+1)) + 2*((1:ℝ)/4)^k = 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    linarith

theorem short (k D : ℕ) :
    3*((D:ℝ)-k) + (∑ i ∈ range k, 6*((1:ℝ)/4)^(i+1)) + 2*((1:ℝ)/4)^k =
      3*(D:ℝ)+2-3*k := by linarith [geometric k]

theorem long (D l : ℕ) :
    (∑ i ∈ range D, 6*((1:ℝ)/4)^(i+1+l)) + 2*((1:ℝ)/4)^(D+l) =
      2*((1:ℝ)/4)^l := by
  simp_rw [pow_add _ _ l, ← mul_assoc]
  rw [← sum_mul, ← add_mul, geometric]

theorem tail {D l : ℝ} (hd : 0 < D) (hl : 1 ≤ l) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    0 ≤ 3*l-2+2*r ∧ 3*l-2+2*r ≤ 3*(D+l)^2/D := by
  constructor
  · linarith
  · rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hu), mul_nonneg hd.le (show 0 ≤ l by linarith)]

theorem bridge (b D s : ℝ) : 3*D+2-3*s+(1+b) = 3*(D+1)+(b-3*s) := by ring

#print axioms second
#print axioms valuation
#print axioms splitUnit
#print axioms center
#print axioms geometric
#print axioms short
#print axioms long
#print axioms tail
#print axioms bridge

end BOC.AxisStair
