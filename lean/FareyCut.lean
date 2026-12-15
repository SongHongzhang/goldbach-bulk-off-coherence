import Mathlib

namespace BOC.FareyCut
open Finset

theorem gap (a b c : ℝ) (hc : |c| ≤ 1/2) :
    (a^2+b^2)/2 ≤ a^2+b^2+2*c*a*b := by
  have ha := (abs_le.mp hc).1
  have hb := (abs_le.mp hc).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (a-b)),
    mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (a+b))]

theorem cross (a b c : ℝ) :
    2 * |c*a*b| ≤ |c| * (a^2+b^2) := by
  rw [abs_mul, abs_mul]
  have e : 2*|a| * |b| ≤ a^2+b^2 := by
    nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]
  nlinarith [mul_le_mul_of_nonneg_left e (abs_nonneg c)]

theorem gram {ι : Type*} (s : Finset ι) (m : ι → ι → ℝ) (a : ι → ℝ)
    (R : ℝ) (hs : ∀ i ∈ s, ∀ j ∈ s, m i j = m j i)
    (hr : ∀ i ∈ s, ∑ j ∈ s, |m i j| ≤ R) :
    |∑ i ∈ s, ∑ j ∈ s, m i j*a i*a j| ≤ R * ∑ i ∈ s, (a i)^2 := by
  have h : (∑ i ∈ s, ∑ j ∈ s, |m i j| * (a i)^2) ≤ R * ∑ i ∈ s, (a i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have d : (∑ i ∈ s, ∑ j ∈ s, |m i j| * (a j)^2) =
      ∑ i ∈ s, ∑ j ∈ s, |m i j| * (a i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hs j hj i hi]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have t : 2 * (∑ i ∈ s, |∑ j ∈ s, m i j*a i*a j|) ≤
      ∑ i ∈ s, ∑ j ∈ s, |m i j| * ((a i)^2+(a j)^2) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => cross _ _ _
  simp only [mul_add, sum_add_distrib] at t
  linarith

theorem energy (z b y : ℝ) (hb : b ≤ 2*z) (hy : 0 ≤ y)
    (h : z^2 ≤ b*y) : z ≤ 2*y := by
  by_contra! he
  nlinarith [mul_le_mul_of_nonneg_right hb hy]

theorem residual {ι : Type*} (s : Finset ι) (x p : ι → ℝ) (r : ι → ι)
    (h : ∑ i ∈ s, (x i-p i)*p (r i) = 0)
    (k : ∑ i ∈ s, p i*(x (r i)-p (r i)) = 0) :
    ∑ i ∈ s, x i*x (r i) =
    (∑ i ∈ s, (x i-p i)*(x (r i)-p (r i))) + ∑ i ∈ s, p i*p (r i) := by
  rw [← add_zero ((∑ i ∈ s, (x i-p i)*(x (r i)-p (r i))) + _), ← h,
      ← add_zero (_ + ∑ i ∈ s, (x i-p i)*p (r i)), ← k]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

end BOC.FareyCut
#print axioms BOC.FareyCut.gap
#print axioms BOC.FareyCut.cross
#print axioms BOC.FareyCut.gram
#print axioms BOC.FareyCut.energy
#print axioms BOC.FareyCut.residual
