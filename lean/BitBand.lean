import Mathlib

namespace BOC.BitBand

variable {p q r : ℝ}

theorem density (h : q = 4*p*(1-p)) :
    3*(p-3/4) = p-q-4*(p-3/4)^2 := by rw [h]; ring

theorem square (h : q = 4*p*(1-p)) :
    p^2 = 3/4*p + (p-q)/4 := by rw [h]; ring

theorem above (h : q = 4*p*(1-p)) :
    p*q = 3/4*p - (p-q)/2 - 4*p*(p-3/4)^2 := by rw [h]; ring

theorem below (h : q = 4*p*(1-p)) (g : r = 4*q*(1-q)) :
    p*q = q/4 + (q-r)/8 + 2*q*(p-1/4)^2 := by rw [g,h]; ring

theorem repay (hq : 0 ≤ q) (hr : 0 ≤ r) (h : q = 4*p*(1-p)) (g : r = 4*q*(1-q)) :
    q/64 ≤ q*(p-1/4)^2 + r*(q-1/4)^2 := by
  by_cases hp : 1/8 ≤ p ∧ p ≤ 3/8
  · have l : 7/16 ≤ q := by nlinarith [hp.1,hp.2]
    have u : q ≤ 15/16 := by nlinarith [hp.1,hp.2]
    have s : 1/64 ≤ 4*(1-q)*(q-1/4)^2 := by
      rcases le_total q (3/4) with a|a
      · calc
          _ ≤ 1 * (3/16:ℝ)^2 := by norm_num
          _ ≤ _ := by gcongr <;> linarith
      · calc
          _ ≤ 1/4 * (1/2:ℝ)^2 := by norm_num
          _ ≤ _ := by gcongr <;> linarith
    rw [g]
    nlinarith only [mul_le_mul_of_nonneg_left s hq, mul_nonneg hq (sq_nonneg (p-1/4))]
  · have t : 1/64 ≤ (p-1/4)^2 := by
      push Not at hp
      by_cases hh : 1/8 ≤ p
      · nlinarith [hp hh]
      · nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left t hq, mul_nonneg hr (sq_nonneg (q-1/4))]

theorem spacing {P C E : ℝ} (he : 0 ≤ E)
    (h : 17/64*P - E ≤ C) (g : C ≤ 3/4*P + E)
    {x y : ℝ} (hx : |x-P| ≤ E) (hy : |y-C| ≤ E) :
    17/64*x-3*E ≤ y ∧ y ≤ 3/4*x+3*E := by
  rw [abs_le] at hx hy
  constructor <;> linarith

theorem transfer (a b t : ℝ) (h : 0 ≤ t) :
    |t*a*b| ≤ t*(a^2+b^2)/2 := by
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg h (sq_nonneg (a+b))]
  · nlinarith only [mul_nonneg h (sq_nonneg (a-b))]

#print axioms density
#print axioms square
#print axioms above
#print axioms below
#print axioms repay
#print axioms spacing
#print axioms transfer
end BOC.BitBand
