import Mathlib

namespace BOC.BitCarry

theorem stop (x y c : ℕ) (hc : c ≤ 1) (h : x = y) :
    (x+y+c)/2 = y := by omega

theorem run (x y c : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hc : c ≤ 1) (h : x ≠ y) :
    (x+y+c)/2 = c ∧ (x+y+c)%2 = 1-c := by omega

theorem rankOne (a b x y : ℝ) :
    ((x + b*y)/2)^2 + (a*(x + b*y)/2)^2 +
       (1 + a^2)*(y-b*x)^2/4 = (1+a^2)*(1+b^2)/4*(x^2+y^2) := by ring

theorem fixed :
    (1+(4/3:ℝ)^2)*(1+(1/16:ℝ)^2)/4 < (17/20:ℝ)^2 ∧
    (1+(6/5:ℝ)^2)*(1+(3/4:ℝ)^2)/4 = 61/64 ∧
    (1+(4/3:ℝ)^2)*(1+(3/4:ℝ)^2)/4 = (25/24:ℝ)^2 := by
  norm_num

open Finset

theorem bound (ρ : ℝ) (h : 0 ≤ ρ) (h' : ρ ≤ 17/20) (j : ℕ) :
    ρ^j + 25/24 * ∑ r ∈ range j, ρ^r ≤ 7 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [sum_range_succ', pow_succ]
    simp only [pow_succ, pow_zero, ← sum_mul]
    nlinarith [mul_le_mul_of_nonneg_left ih h]

theorem prefixBound (ρ : ℝ) (h : 0 ≤ ρ) (h' : ρ^2 = 61/64) (j : ℕ) :
    ∑ r ∈ range j, ρ^r ≤ 64 := by
  have ht : ρ ≤ 63/64 := by nlinarith
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [sum_range_succ']
    simp only [pow_succ,pow_zero, ← sum_mul]
    nlinarith [mul_le_mul_of_nonneg_left ih h]

theorem tail (d R : ℕ) (h : 32*d ≤ R) :
    (16:ℝ)^d * (5/6:ℝ)^R ≤ (15/16:ℝ)^R := by
  have h1 : (16:ℝ)^d ≤ (9/8:ℝ)^R := by
    calc
      _ ≤ ((9/8:ℝ)^32)^d := by gcongr; norm_num
      _ = (9/8:ℝ)^(32*d) := (pow_mul _ _ _).symm
      _ ≤ _ := by gcongr; norm_num
  calc
    _ ≤ (9/8:ℝ)^R * (5/6:ℝ)^R := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

theorem leakage {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, b ≤ w i) :
    b^2 * ∑ i ∈ s, (a i)^2 ≤ ∑ i ∈ s, (w i*a i)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (h i hi) _) (sq_nonneg _)

#print axioms stop
#print axioms run
#print axioms rankOne
#print axioms fixed
#print axioms bound
#print axioms prefixBound
#print axioms tail
#print axioms leakage
end BOC.BitCarry
