import Mathlib

namespace BOC.BitTri

theorem pairMinor (a b : ℤ) :
    a*b - 0*(a*b) = a*b ∧ 0*(a*b)-a*b = -(a*b) := by simp

theorem gather {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, w i ≤ t*v i) :
    ∑ i ∈ s, w i ≤ t * ∑ i ∈ s, v i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem plateau {a b x : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hx : 1 ≤ x) :
    2*(a+b) ≤ (a/x+b)*(x+1) := by
  have hp : 0 < x := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ b*x-a by nlinarith)]

theorem optimum {a b x : ℝ} (hx : 1 ≤ x) :
    (a/x+b)*(x+1) - (a+b+2*Real.sqrt a*Real.sqrt b) =
      (a+b*x^2-2*x*Real.sqrt a*Real.sqrt b)/x := by
  have hp : 0 < x := by linarith
  field_simp
  ring

theorem residual {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a+b*x^2-2*x*Real.sqrt a*Real.sqrt b =
      (Real.sqrt a - x*Real.sqrt b)^2 := by
  linear_combination -1 * Real.sq_sqrt ha - x^2 * Real.sq_sqrt hb

theorem loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ 2*(a+b)*(Real.sqrt a-Real.sqrt b)^2 ∧
    (a+b)*(Real.sqrt a-Real.sqrt b)^2 ≤ (a-b)^2 := by
  have e : (a-b)^2 = (Real.sqrt a+Real.sqrt b)^2*(Real.sqrt a-Real.sqrt b)^2 := by
    rw [← mul_pow, ← sq_sub_sq,Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [e]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a-Real.sqrt b)]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

theorem direction {p m x : ℝ} (hm : 0 ≤ m) (hx : x = p - m) :
    max (max m (p/2) - (p+m-max m (p/2))) 0 = max (-x) 0 := by
  rw [hx]
  rcases le_total (p/2) m with h|h
  · rw [max_eq_left h]
    congr 1; ring
  · rw [max_eq_right h, max_eq_right (by linarith : p/2 - (p+m-p/2) ≤ 0),
      max_eq_right (by linarith : -(p-m) ≤ 0)]

theorem amplify {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) (k : ℕ) :
    1-x^k ≤ k*(1-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [pow_le_one₀ h h' (n := k)]

#print axioms pairMinor
#print axioms gather
#print axioms plateau
#print axioms optimum
#print axioms residual
#print axioms loss
#print axioms direction
#print axioms amplify
end BOC.BitTri
