import Mathlib
namespace BOC.HeightTrogon
open Finset

theorem transfer (n s u x y v r : ℝ) (hn : 0 < n) (hs : 0 < s)
    (e : |u-s/n*(x-y)| ≤ s/n*r) (h : v ≤ x-y-r) :
    s*v ≤ n*u := by
  have k := (abs_le.mp e).1
  field_simp at k
  nlinarith [mul_le_mul_of_nonneg_left h hs.le]

theorem logBoundary (S A x y : ℝ) (hs : 0 < S) (ha : 0 < A) (hy : 0 < Real.cos y) :
    S*Real.exp (-x)*Real.cos y ≥ A ↔
    x - Real.log (Real.cos y) ≤ Real.log (S/A) := by
  have he : 0 < S*Real.exp (-x)*Real.cos y := by positivity
  rw [ge_iff_le, ← Real.log_le_log_iff ha he, Real.log_mul (by positivity) hy.ne',
    Real.log_mul hs.ne' (by positivity), Real.log_exp,Real.log_div hs.ne' ha.ne']
  constructor <;> intro h <;> linarith

theorem threshold (x y r : ℝ) (h : y^2 ≤ r^2-x^2) (u : r ≤ 1/2)
    (v : x ≤ r) : x+y^2 ≤ r := by nlinarith

theorem atEdge (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    -Real.log (1-x) ≤ 2*x := by
  have h : 0 < 1-x := by linarith
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at e
  have k : (1-x)⁻¹ ≤ 2*x+1 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith
  linarith

theorem exactEdge : Real.exp (-(Real.log (3/2))) = 2/3 := by
  rw [Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

theorem mismatch (a b r : ℝ) (h : 9/10 ≤ a) (u : b ≤ 2/3+r) (v : r ≤ 1/30) :
    b ≤ a-1/5 := by linarith

theorem radius (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a < b*c) : Real.log (a/b) < Real.log c := by
  exact Real.log_lt_log (by positivity) ((div_lt_iff₀ hb).mpr (by linarith))

theorem ratio (s H r y : ℝ) (e : |y| ≤ H^(-1:ℤ)) (k : r ≤ s) :
    r-y ≤ s+H⁻¹ := by
  simp only [zpow_neg_one] at e
  linarith [(abs_le.mp e).1]

#print axioms transfer
#print axioms logBoundary
#print axioms threshold
#print axioms atEdge
#print axioms exactEdge
#print axioms mismatch
#print axioms radius
#print axioms ratio
end BOC.HeightTrogon
