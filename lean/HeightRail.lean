import Mathlib

namespace BOC.HeightRail

open Finset

theorem sameGram (a b : ℝ) :
    a + b - |a-b| = 2 * min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring

theorem energy (A B : ℝ) :
    (A+3*B/4)^2+7*(B/4)^2=A^2+B^2+3/2*A*B := by ring

theorem overlap (C K O : ℝ) :
    (C-O)^2+(K-O)^2+3/2*(C-O)*(K-O) =
      C^2+K^2+3/2*C*K-7/2*O*(C+K-O) := by ring

theorem layer (C K O : ℝ) : (C-O)-(K-O)=C-K := by ring

theorem centered (C K M : ℝ) :
    (C-K)-(C-M)=M-K := by ring

theorem tailBounds (C K O : ℝ) (ho : 0 ≤ O) (hc : O ≤ C) (hk : O ≤ K) :
    (C-O)^2 ≤ (C-O)^2+(K-O)^2+3/2*(C-O)*(K-O) ∧
    (C-O)^2+(K-O)^2+3/2*(C-O)*(K-O) ≤ (C+K)^2 := by
  have ha := sub_nonneg.mpr hc
  have hb := sub_nonneg.mpr hk
  constructor
  · nlinarith [mul_nonneg ha hb]
  · calc
      _ ≤ (C-O+(K-O))^2 := by nlinarith [mul_nonneg ha hb]
      _ ≤ _ := by gcongr <;> linarith

theorem chord (a : ℝ) :
    (Real.cos a-1)^2+(Real.sin a)^2=2*(1-Real.cos a) := by
  nlinarith [Real.sin_sq_add_cos_sq a]

theorem pairCalibration (s c t : ℝ) (ht : t ≠ 0) (hc : c ≠ 1) :
    ((1-s/t)/(1-c))*(1-c)+s/t=1 := by
  have h : 1-c ≠ 0 := by exact sub_ne_zero.mpr (Ne.symm hc)
  field_simp
  ring

theorem affineSquare (a b x y : ℝ) (h : x^2+y^2=1) :
    ((x-a)^2+(y+b)^2-((1-a)^2+b^2))/2=a*(1-x)+b*y := by
  nlinarith

#print axioms sameGram
#print axioms energy
#print axioms overlap
#print axioms layer
#print axioms centered
#print axioms tailBounds
#print axioms chord
#print axioms pairCalibration
#print axioms affineSquare

end BOC.HeightRail
