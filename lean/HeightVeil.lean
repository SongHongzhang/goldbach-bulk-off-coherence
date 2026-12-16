import Mathlib

namespace BOC.HeightVeil

open Finset

theorem meanSquare {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (x : ι → κ → ℝ) (c d : ι → ℝ)
    (h : ∀ i j, ∑ a, x i a*x j a = if i=j then d i else 0) :
    ∑ a, (∑ i, c i*x i a)^2 = ∑ i, c i^2*d i := by
  simp_rw [sq, sum_mul_sum]
  have e (a : κ) (i j : ι) :
      c i*x i a*(c j*x j a)=c i*c j*(x i a*x j a) := by ring
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← mul_sum,h]
  simp [mul_ite]

theorem select {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : ∑ i, (a i)^2 ≤ Fintype.card ι*x/2)
    (hb : ∑ i, (b i)^2 ≤ Fintype.card ι*y/2) :
    ∃ i, (a i)^2 ≤ x ∧ (b i)^2 ≤ y := by
  by_contra! h
  have e : ∑ _i : ι, x*y < ∑ i, ((a i)^2*y+(b i)^2*x) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    rcases le_or_gt ((a i)^2) x with r|r
    · nlinarith [mul_nonneg (sq_nonneg (a i)) hy.le, mul_lt_mul_of_pos_right (h i r) hx]
    · nlinarith [mul_nonneg (sq_nonneg (b i)) hx.le, mul_lt_mul_of_pos_right r hy]
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← sum_mul,← sum_mul] at e
  nlinarith [mul_le_mul_of_nonneg_right ha hy.le,mul_le_mul_of_nonneg_right hb hx.le]

theorem productBound (x y m s : ℝ) (hx : x^2 ≤ 2*m*s^2)
    (hy : y^2 ≤ 2*m) : (x*y)^2 ≤ 4*m^2*s^2 := by
  rw [mul_pow]
  nlinarith [mul_le_mul hx hy (sq_nonneg y) ((sq_nonneg x).trans hx)]

theorem budget (s m D h : ℝ) (hs : 0 ≤ s) (hm : h^4 ≤ m)
    (hh : 1 ≤ h) (hd : 8*m*s ≤ D*h) : 8^2*m*s^2*h^2 ≤ D^2 := by
  have hpos : 0 < h := by linarith
  have mpos : 0 < m := lt_of_lt_of_le (by positivity) hm
  apply le_of_mul_le_mul_right _ (show 0 < h^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 8^2*m*s^2 by positivity),
    pow_le_pow_left₀ (by positivity) hd 2]

theorem roundBound (x a b : ℝ) (hx : |x| ≤ b) (ha : |a| ≤ b) :
    x^2+2*a^2 ≤ 3*b^2 := by
  nlinarith [sq_abs x,sq_abs a,abs_nonneg x,abs_nonneg a]

theorem block (T b C : ℝ) (hb : 0 < b) (hc : 0 < C) (h : T=b*C) :
    Real.log T - Real.log b = Real.log C := by
  rw [h, Real.log_mul hb.ne' hc.ne']
  ring

#print axioms meanSquare
#print axioms select
#print axioms productBound
#print axioms budget
#print axioms roundBound
#print axioms block

end BOC.HeightVeil
