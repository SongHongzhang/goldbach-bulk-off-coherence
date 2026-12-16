import Mathlib

namespace BOC.HeightDial

open Finset

theorem congruence {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    ((1+(4:ℤ) • M).det : ZMod 4) = 1 := by
  rw [Matrix.det_one_add_smul]
  push_cast
  simp [show (4:ZMod 4)=0 by decide, show (16:ZMod 4)=0 by decide]

theorem odd (x : ZMod 4) (hx : x=1 ∨ x=3) : x*x=1 := by
  rcases hx with rfl | rfl <;> decide

theorem combine : ∀ a b : ZMod 4, (a=1 ∨ a=3) → (b=1 ∨ b=3) →
    a*b = 1+(a-1)+(b-1) ∧ (a*b=1 ∨ a*b=3) := by decide

theorem product {ι : Type*} (v : ι → ZMod 4) (h : ∀ i, v i=1 ∨ v i=3)
    (s : Finset ι) :
    ∏ i ∈ s, v i = 1+∑ i ∈ s, (v i-1) ∧
    ((∏ i ∈ s, v i)=1 ∨ (∏ i ∈ s, v i)=3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    obtain ⟨he, ho⟩ := combine _ _ (h i) ih.2
    refine ⟨?_,ho⟩
    rw [he, ih.1]
    ring

theorem normalize : ∀ s a : ZMod 4, (s=1 ∨ s=3) → (a=1 ∨ a=3) →
    s*(s+(a-1))=a := by decide

theorem direction (d : ℤ) (h : (d : ZMod 4)=1) :
    ((|d| : ℤ) : ZMod 4)=1 ↔ 0 < d := by
  rcases lt_trichotomy d 0 with hn | hz | hp
  · rw [abs_of_neg hn, Int.cast_neg, h]
    simp [show (-1:ZMod 4) ≠ 1 by decide, not_lt.mpr hn.le]
  · subst d
    rw [Int.cast_zero] at h
    exact False.elim ((show (0:ZMod 4) ≠ 1 by decide) h)
  · rw [abs_of_pos hp, h]
    simp [hp]

theorem gap (x t : ℝ) (hx : 0 < x) (hl : t ≤ x) (hu : x ≤ 2*t) :
    3*|x-t| ≤ |x+t| := by
  rw [abs_of_nonneg (by linarith : 0 ≤ x-t),abs_of_nonneg (by linarith : 0 ≤ x+t)]
  linarith

theorem step (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    |x-t| ≤ |x+t| := by
  rw [abs_of_nonneg (add_nonneg hx ht)]
  exact abs_le.mpr (by constructor <;> linarith)

theorem schur (z f : ℝ) (hf : f ≤ -1/3000) (hz : z ≤ 11+65536*f) :
    z < -10 := by linarith

theorem loss (d D e E : ℝ) (hd : 0 ≤ d-D) (he : e-E < 1/4)
    (h : 1 ≤ e-d) : 3/4 < E-D := by linarith

theorem quadratic (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h : 0 ≤ 1-x+x^2 := by nlinarith [sq_nonneg (x-1)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) h,
    mul_nonneg hx (sq_nonneg x)]

theorem rational (a b c d L : ℕ) (h : a*d ≠ c*b) (hb : b ≤ L) (hd : d ≤ L) :
    b*d ≤ L^2 * (a*d-c*b + (c*b-a*d)) := by
  calc
    b*d ≤ L^2 := by rw [sq]; gcongr
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

#print axioms quadratic
#print axioms rational
#print axioms congruence
#print axioms odd
#print axioms combine
#print axioms product
#print axioms normalize
#print axioms direction
#print axioms gap
#print axioms step
#print axioms schur
#print axioms loss

end BOC.HeightDial
