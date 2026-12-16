import Mathlib
namespace BOC.HeightKea

theorem overlap (p a b : ℕ) (hp : 2 < p) (ha : 0 < a) (ha' : a ≤ 2)
    (hb : b=0) : ¬ a ≡ b [MOD p] := by
  subst b
  rw [Nat.modEq_zero_iff_dvd, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (by omega)]
  omega

theorem progression (n d l : ℝ) (hl : 0 < l) (hd : 0 < d) (hle : l ≤ d) :
    l / d * (n/l + 1) ≤ n/d + 1 := by
  field_simp
  linarith

theorem divisorCost (p : ℝ) (hp : 9 ≤ p) : 3 ≤ Real.sqrt p := by
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

theorem reciprocalTail (k : ℝ) (hk : 1 ≤ k) :
    1/(k+1)^2 ≤ 1/k - 1/(k+1) := by
  have : 0 < k := by linarith
  field_simp
  linarith

theorem squareNorm (a b : ℝ) (h : a^2+b^2=1) :
    (1+a)^2 + b^2 = 2+2*a := by nlinarith

theorem logBound (u : ℝ) (hu : -(1/2) ≤ u) :
    u-2*u^2 ≤ Real.log (1+u) ∧ Real.log (1+u) ≤ u := by
  have h : 0 < 1+u := by linarith
  have t := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at t
  have l : (1+u)⁻¹ ≤ 1-u+2*u^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1+2*u by linarith)]
  constructor <;> linarith [Real.log_le_sub_one_of_pos h]

theorem background (n m r s : ℝ) :
    2*(2*n-m)+4*r+2*(m-r)+2*s=4*n+2*(r+s) := by ring

theorem localPrice (n m r : ℝ) :
    2*(2*n-m)+(m-r)+r/2=4*n-m-r/2 := by ring

#print axioms overlap
#print axioms progression
#print axioms divisorCost
#print axioms reciprocalTail
#print axioms squareNorm
#print axioms logBound
#print axioms background
#print axioms localPrice
end BOC.HeightKea
