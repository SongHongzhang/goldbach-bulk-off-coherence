import Mathlib

namespace BOC.HeightNukupuu

open Real

theorem lowerLog (x : ℝ) (h : -1/2 ≤ x) :
    x-2*x^2 ≤ Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at a
  have b : x-2*x^2 ≤ 1-(1+x)⁻¹ := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  linarith

theorem upperLog (x : ℝ) (h : -1/2 ≤ x) :
    Real.log (1+x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith)]

theorem centered (x u : ℝ) (hu : 0 < u) (hx : -u/2 ≤ x) :
    x-2*x^2/u ≤ u * Real.log (1+x/u) ∧ u * Real.log (1+x/u) ≤ x := by
  have a : -1/2 ≤ x/u := (le_div_iff₀ hu).mpr (by linarith)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (lowerLog (x/u) a) hu.le)
    field_simp
    ring_nf
    exact le_rfl
  · refine le_trans (mul_le_mul_of_nonneg_left (upperLog (x/u) a) hu.le) ?_
    field_simp
    exact le_rfl

theorem scale (a b x y : ℝ) (hb : 0 < b) :
    (a / b)*(b*x + b*y) = a*(x+y) := by
  field_simp

theorem perturb (x t e : ℝ) (h : |x-t| ≤ e) : t-e ≤ x ∧ x ≤ t+e := by
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith

theorem traceFree {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x : ℝ)
    (h : ∑ i ∈ s, f i = 0) :
    ∑ i ∈ s, (x + f i)^2 = (s.card:ℝ) * x^2 + ∑ i ∈ s, (f i)^2 := by
  simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, h, mul_zero, add_zero]

#print axioms lowerLog
#print axioms upperLog
#print axioms centered
#print axioms scale
#print axioms perturb
#print axioms traceFree

end BOC.HeightNukupuu
