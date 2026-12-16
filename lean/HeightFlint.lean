import Mathlib

namespace BOC.HeightFlint

open Finset

theorem upper (x : ℝ) (h : 1+x ≠ 0) :
    Real.log |1+x| ≤ x+x^2/2 := by
  have a := Real.log_le_sub_one_of_pos (sq_pos_of_ne_zero h)
  rw [Real.log_pow, ← Real.log_abs (1+x)] at a
  norm_num at a
  rw [Real.log_abs]
  linarith

theorem near (x : ℝ) (hx : |x| ≤ 1/2) :
    |Real.log (1+x)-x| ≤ 2*x^2 := by
  have h : 0 < 1+x := by linarith [neg_le_abs x]
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at l
  have c : (1+x)⁻¹ ≤ 1-x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith [neg_le_abs x])]
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [Real.log_le_sub_one_of_pos h]

theorem far (x b : ℝ) (hx : 1/2 ≤ |x|) (hb : 0 ≤ b)
    (hz : 1+x ≠ 0) (h : -b ≤ Real.log |1+x|) :
    |Real.log |1+x| - x| ≤ (4*b+2)*x^2 := by
  have g : 1/4 ≤ x^2 := by nlinarith [sq_abs x]
  have t : b ≤ 4*b*x^2 := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (x-1/2)]
  · nlinarith [upper x hz]

theorem combine {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (h : ∀ i, 1+x i ≠ 0) (g : 0 ≤ ∑ i, Real.log |1+x i|) :
    -(∑ i, (x i)^2)/2 ≤ ∑ i, x i := by
  have e := sum_le_sum (s := univ) (fun i _ => upper (x i) (h i))
  rw [sum_add_distrib, ← sum_div] at e
  linarith

theorem minimal (q k : ℕ) (hq : 1 < q)
    (g : k ∣ q-1 ∨ k ∣ q+1) : k ≤ q+1 ∧ 0 < q := by
  rcases g with h|h
  · have := Nat.le_of_dvd (by omega : 0 < q-1) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < q+1) h
    omega

theorem weight (m d q l : ℝ) (hd : 0 < d) (hq : 0 < q) :
    (m/d)*(d*l/q)=m*l/q := by field_simp

theorem diff (m k t l : ℝ) (hk : k=4*m) :
    k*(l+2*t) = 8*(m*t)+k*l := by rw [hk];ring

#print axioms upper
#print axioms near
#print axioms far
#print axioms combine
#print axioms minimal
#print axioms weight
#print axioms diff

end BOC.HeightFlint
