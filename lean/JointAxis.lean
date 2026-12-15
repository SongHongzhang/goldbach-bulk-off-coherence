import Mathlib

namespace BOC.JointAxis
open Finset
open scoped RealInnerProductSpace

theorem restore (q : ℝ) (hq : q < 1) :
    (1-q)/(1-q) = 1 := div_self (by linarith)

theorem center {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (q : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hm : ∑ i ∈ s, p i*a i = q)
    (hv : ∑ i ∈ s, p i*(a i)^2 = q) (hq : q < 1) :
    (∑ i ∈ s, p i*((a i-q)/(1-q))) = 0 ∧
    (∑ i ∈ s, p i*((a i-q)/(1-q))^2) = q/(1-q) := by
  have he : 1-q ≠ 0 := by linarith
  constructor
  · simp_rw [← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib, ← sum_mul, hp, hm]
    ring
  · calc
      _ = ∑ i ∈ s, (p i*(a i)^2 - p i*a i*(2*q) + p i*q^2)/(1-q)^2 := by
        apply sum_congr rfl
        intros
        rw [div_pow, ← mul_div_assoc]
        congr 1
        ring
      _ = _ := by
        rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hp, hm, hv]
        field_simp
        ring

theorem gap (q : ℝ) (hq : q ≤ 1/2) :
    q/(1-q)-q ≤ 2*q^2 := by
  rw [sub_le_iff_le_add,div_le_iff₀ (show 0 < 1-q by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg q)]

theorem saving {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (a b : ℝ) (h : ⟪x,y-x⟫ = 0)
    (hx : a ≤ ‖x‖^2) (hy : ‖y‖^2 ≤ b) : ‖y-x‖^2 ≤ b-a := by
  have h1 := norm_add_sq_real x (y-x)
  rw [add_sub_cancel, h] at h1
  linarith

theorem cross {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y u v : V) :
    ⟪x-u,y-v⟫ = ⟪x,y⟫ - ⟪x,v⟫ - ⟪u,y⟫ + ⟪u,v⟫ := by
  simp only [inner_sub_left,inner_sub_right]
  ring

theorem cap (i j f g : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hf : i ≤ f) (hg : j ≤ g) :
    i*j ≤ f*g := mul_le_mul hf hg hj (hi.trans hf)

end BOC.JointAxis
#print axioms BOC.JointAxis.restore
#print axioms BOC.JointAxis.center
#print axioms BOC.JointAxis.gap
#print axioms BOC.JointAxis.saving
#print axioms BOC.JointAxis.cross
#print axioms BOC.JointAxis.cap
