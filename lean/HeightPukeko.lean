import Mathlib

namespace BOC.HeightPukeko

open Finset

theorem clipping {ι : Type} [Fintype ι] (k : ι → ℤ) (b : ℤ) :
    (∑ i, k i) + ∑ i, min 0 (b - k i) = ∑ i, min (k i) b := by
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by omega)

theorem oddGap (b t : ℤ) : 2*b+1 ≠ 2*t := by omega

theorem band (h p f w : ℝ) (hf : 0 ≤ f) (a : ℝ) (ha : 0 < a)
    (e b : ℝ) (he : |e| ≤ 4) (hb : |b-a*(h-w)| ≤ 1) :
    |max 0 (a*(p-f)+e-b)-a*max 0 (p-f-(h-w))| ≤ 5 ∧
    max 0 (a*(p-f)+e-b) ≤ a*max 0 (p-(h-w))+5 := by
  rw [abs_le] at he hb
  rw [mul_max_of_nonneg _ _ ha.le, mul_zero, mul_sub a (p-f)]
  have ht := mul_le_mul_of_nonneg_left
    (show p-f-(h-w) ≤ p-(h-w) by linarith) ha.le
  rw [mul_sub a (p-f)] at ht
  constructor
  · rw [abs_le]
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  · rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    simp only [max_def]
    split_ifs <;> linarith

theorem counting (x t q v h : ℝ) (ht : t ≠ 0) :
    (x/(t*h)) * (x/h) * (t*v/q) = x^2*v/(q*h^2) := by
  by_cases hh : h = 0
  · simp [hh]
  by_cases hq : q = 0
  · simp [hq]
  field_simp

theorem combined (h v r w : ℝ) (hh : h ≠ 0) :
    (h*w)*(v*w*r/h^2) = r*v*w^2/h := by field_simp

theorem boundary (h v r w : ℝ) (hr : r ≠ 0) (hv : v ≠ 0)
    (hh : h ≠ 0) (h1 : w^2 = h/(r*v)) : r*v*w^2/h = 1 := by
  rw [h1]
  field_simp

#print axioms clipping
#print axioms oddGap
#print axioms band
#print axioms counting
#print axioms combined
#print axioms boundary

end BOC.HeightPukeko
