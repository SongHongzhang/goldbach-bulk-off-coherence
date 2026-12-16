import Mathlib

namespace BOC.HeightNoise

open Finset

theorem second {ι : Type*} (s : Finset ι) (f : ι → ℝ) (m : ℝ) :
    (∑ i ∈ s, (f i-m)^2) =
      ∑ i ∈ s, (f i)^2 - 2*m*∑ i ∈ s, f i + s.card*m^2 := by
  rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem empty {ι : Type*} [DecidableEq ℝ] (s : Finset ι) (f : ι → ℝ) (m : ℝ) :
    ((s.filter fun i => f i = 0).card : ℝ) * m^2 ≤ ∑ i ∈ s, (f i-m)^2 := by
  classical
  let t := s.filter fun i => f i = 0
  calc
    _ = ∑ _i ∈ t, m^2 := by simp [t]
    _ = ∑ i ∈ t, (f i-m)^2 := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
      ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

theorem good (a b e t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b ≤ 1)
    (ht : 0 ≤ t) (he : e=0 ∨ e=1) (h : e=0 → t ≤ 1-b) :
    t*(a-e) ≤ a*(1-b) := by
  rcases he with he|he
  · rw [he, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (h he) ha
  · rw [he]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos ht (by linarith))
      (mul_nonneg ha (by linarith))

theorem tail (p e t : ℝ) (hp : 2/5 ≤ p) (he : e ≤ 1/8) (ht : 0 ≤ t) :
    t/4 ≤ t*(p-e) := by nlinarith

theorem symm (p q : ℝ) : p*(1-q) - q*(1-p) = p-q := by ring

theorem flip (a b : ℝ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    (a-b)^2 = a*(1-b)+b*(1-a) := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb]

theorem pay (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    r*(a+b)/2 ≤ r*(1-r)*a + r*(1-r)*b := by
  have h := mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (add_nonneg ha hb)
  linarith

theorem moment (a b r : ℝ) :
    a*r*(1-r)+b*r*(1-r)+((a-b)*r)^2 =
    (a+b)*r+(a*(a-1)+b*(b-1)-2*a*b)*r^2 := by ring

#print axioms second
#print axioms empty
#print axioms good
#print axioms tail
#print axioms symm
#print axioms flip
#print axioms pay
#print axioms moment
end BOC.HeightNoise
