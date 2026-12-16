import Mathlib

namespace BOC.HeightDove

theorem moment (k : ℕ) (hk : 0 < k) :
    (2^k-1:ℝ)*(1-1/2^(k+1))/(k*(k+1):ℝ) =
    ((2:ℝ)^k-1)*(2^(k+1)-1)/(2^(k+1)*k*(k+1)) := by
  have hp : 0 < (k:ℝ) := by positivity
  field_simp

theorem lipschitz (x y : ℝ) (hy : -(239/1000) < y)
    (h : |x-y| ≤ 2*(22/7)*(3/8)/256) : -(1/4) < x := by
  linarith [(abs_le.mp h).1]

theorem large (x t : ℝ) (ht : 1 ≤ t)
    (h : |x| *(2*3*t)^2 ≤ 6) : -(1/4) < x := by
  have h1 : 36 ≤ (2*3*t)^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
  linarith [neg_le_abs x]

theorem positive (x : ℝ)
    (h : 693/2000 - (2*(22/7)/10)^2*(7/16)/2 ≤ x) : 1/2 < 2*x := by
  linarith

theorem negative (x y z : ℝ)
    (hz : z ≤ -(215/1000)) (h : x+y ≤ 2*z + (2*(22/7)/10)^2*(7/16)) :
    1/2 < -2*(x+y) := by linarith

theorem weight (T M : ℝ) (ht : 0 ≤ T) (hu : T ≤ 1) (hm : 1/2 < M) :
    0 ≤ T/(2*M) ∧ T/(2*M) ≤ 1 ∧ T/(2*M)*M = T/2 := by
  have hp : 0 < M := by linarith
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2*M)).mpr (by linarith), ?_⟩
  field_simp

theorem cap (x w : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) (hx : -(1/4) < x) :
    -2*w*x < 1/2 := by
  rcases hw.eq_or_lt with h|h
  · rw [← h]; norm_num
  · nlinarith [mul_lt_mul_of_pos_left hx h]

theorem halfPair (d k : ℤ) (hd : d = 2*k+1) :
    d-2*k = 1 ∧ 2*(k+1)-d = 1 := by omega

theorem evenPair (d k : ℤ) (hd : d = 2*k) :
    2*(k+2)-d = 4 ∧ d-2*(k-2) = 4 := by omega

#print axioms moment
#print axioms lipschitz
#print axioms large
#print axioms positive
#print axioms negative
#print axioms weight
#print axioms cap
#print axioms halfPair
#print axioms evenPair

end BOC.HeightDove
