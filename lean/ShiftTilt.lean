import Mathlib

open Finset

namespace BOC.ShiftTilt

theorem gcdProduct {ι : Type*} (w : ℕ) (s : Finset ι) (f : ι → ℕ) :
    Nat.gcd w (∏ i ∈ s, f i) ∣ ∏ i ∈ s, Nat.gcd w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (gcd_mul_dvd_mul_gcd w (f i) (∏ j ∈ s, f j)).trans
      (mul_dvd_mul dvd_rfl ih)

theorem cover {ι : Type*} (w : ℕ) (s : Finset ι) (f : ι → ℕ)
    (hw : w ∣ ∏ i ∈ s, f i) : w ∣ ∏ i ∈ s, Nat.gcd w (f i) := by
  exact (Nat.dvd_gcd (dvd_refl w) hw).trans (gcdProduct w s f)

theorem overlap (r : ℕ) : 2*r ≤ 2 + r*(r-1) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [h]
  rcases Nat.eq_or_lt_of_le h with h' | h'
  · subst r
    decide
  nlinarith [Nat.sub_add_cancel h, Nat.mul_sub_left_distrib r r 1]

theorem count {p b s : ℕ} (hk : 2 ≤ p+b)
    (h : s*p < 2*s*(b+1)) : p+b ≤ 4*b := by
  have hp : p < 2*(b+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    nlinarith
  omega

theorem power {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    {k b : ℕ} (hk : k ≤ 4*b) : (x^b)^4 ≤ x^k := by
  rw [← pow_mul, mul_comm b]
  exact pow_le_pow_of_le_one hx hu hk

theorem budget :
    (1/2 : ℝ) + 2*(49/200) - 1 = -1/100 ∧
    (1/5 : ℝ) - 1/4 = -1/20 ∧ (6:ℝ)/3 - 18/100 > 1 := by norm_num

end BOC.ShiftTilt
#print axioms BOC.ShiftTilt.gcdProduct
#print axioms BOC.ShiftTilt.cover
#print axioms BOC.ShiftTilt.overlap
#print axioms BOC.ShiftTilt.count
#print axioms BOC.ShiftTilt.power
#print axioms BOC.ShiftTilt.budget
