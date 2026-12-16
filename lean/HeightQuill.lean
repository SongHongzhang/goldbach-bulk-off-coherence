import Mathlib

namespace BOC.HeightQuill

open Finset

theorem exponents : (4/3:ℝ)^2 < 2 ∧ (4/3:ℝ)^2 + 2*(4/3) < 5 := by norm_num

theorem firstReturn (r j : ℕ) (hj : 0 < j) (h : r ∣ j) : r ≤ j :=
  Nat.le_of_dvd hj h

theorem tail {ι : Type*} (s : Finset ι) (a : ι → ℝ) (e : ι → ℕ)
    (r : ℕ) (ρ : ℝ) (hρ : 1 ≤ ρ) (h : ∀ i ∈ s, r ≤ e i) :
    ρ^r * |∑ i ∈ s, a i| ≤ ∑ i ∈ s, ρ^(e i) * |a i| := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs a s)
    (pow_nonneg (by linarith) _)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hρ (h i hi)) (abs_nonneg _)

theorem powerSum {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    (a : κ → ℝ) (e : κ → ℕ) (ρ : ℝ) :
    (∑ x : ι → κ, ρ^(∑ i, e (x i)) * ∏ i, a (x i)) =
      (∑ j, ρ^(e j)*a j)^Fintype.card ι := by
  simp_rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : ι) j => ρ^(e j)*a j)]
  simp

theorem smallLog (x : ℝ) (hx : |x| ≤ 1/4) :
    |Real.exp x-1| ≤ 2*|x| := by
  have a := Real.add_one_le_exp x
  have b := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at b
  have e : Real.exp x ≤ 2 := by
    nlinarith [(abs_le.mp hx).2,Real.exp_pos x]
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs x,abs_nonneg x]
  · nlinarith [le_abs_self x,abs_nonneg x,Real.exp_pos x]

theorem isolate (N T : ℝ) (b : ℤ) (h : |N - (T + b)| < 1/2) :
    T - 1/2 ≤ N ↔ 0 ≤ b := by
  constructor
  · intro hn
    by_contra! hb
    have e : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    linarith [(abs_lt.mp h).2]
  · intro hb
    have e : (0:ℝ) ≤ b := by exact_mod_cast hb
    linarith [(abs_lt.mp h).1]

theorem sign (D f c b : ℝ) (hd : 3000 ≤ D) (hf : f ≤ -1/3000)
    (hc : |c-f| ≤ 1/12000) (hb : |b-D*c| ≤ 1/2) : b < 0 := by
  have e : c ≤ -1/4000 := by linarith [(abs_le.mp hc).2]
  nlinarith [(abs_le.mp hb).2]

#print axioms exponents
#print axioms firstReturn
#print axioms tail
#print axioms powerSum
#print axioms smallLog
#print axioms isolate
#print axioms sign

end BOC.HeightQuill
