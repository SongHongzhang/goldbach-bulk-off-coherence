import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepTrace

theorem support (k c a z : ℕ) (hw : 2*(c-a)+z ≤ k) :
    2*c+z ≤ k+2*a := by omega

theorem compare (c a t u m B k d q X Y η : ℝ)
    (hq : 2 ≤ q) (ha : 0 ≤ a)
    (hx : B+c+t/m-η ≤ X) (hy : Y ≤ B+(c-a)+u/m+η)
    (hk : k ≤ Y) (hs : q*(X-k) ≤ d-k)
    (z : ℝ) (hz : 2*c+z ≤ k+2*a) :
    2*c+z+q*((t-u)/m) ≤ d+2*q*η := by
  have h : a+(t-u)/m-2*η ≤ X-k := by
    rw [sub_div]
    linarith
  have hq' : 0 ≤ q := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h hq']

theorem capacity (t u m z τ : ℝ) (hm : 0 < m) (h : τ ≤ z+(t-u)) :
    τ ≤ z+m*((t-u)/m) := by
  rw [mul_div_cancel₀ _ hm.ne']
  exact h

theorem cover (z t u τ : ℕ) (hu : u ≤ t) (hc : τ ≤ z+(t-u)) :
    τ+u ≤ z+t := by omega

theorem matched (t u z : ℕ) (hu : u ≤ z) : t ≤ z+(t-u) := by omega

theorem loss (d c z u t m η : ℝ)
    (hl : 2*c+z+(t-u) ≤ d+2*m*η) (hz : 0 ≤ z) :
    2*c+t ≤ d+u+2*m*η := by linarith

theorem excess (k c a L z u m η : ℝ) (hm : 0 < m)
    (hc : 2*c+z ≤ k+2*a) (hu : 2*u ≤ m*z+2*L)
    (hk : k ≤ 2*c-a+u/m+η) :
    k ≤ 2*c+2*η+2*L/m := by
  have hu' : u/m ≤ z/2+L/m := by
    field_simp
    linarith
  rw [mul_div_assoc]
  linarith

theorem fixed (d k c t m η L : ℝ) (hm : 2 ≤ m)
    (hk : k ≤ 2*c+2*η+2*L/m) (hs : m*(2*c+t/m-η-k) ≤ d-k) :
    2*c+t ≤ d+(3*m-2)*η+2*(1-1/m)*L := by
  have hm' : 0 < m := by linarith
  have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ m-1 by linarith)
  field_simp at hs h ⊢
  nlinarith [mul_le_mul_of_nonneg_left hs hm'.le]

theorem radix (m s t : ℝ) (hs : 0 < s) :
    m*((t/s)) - t = (m-s)*t/s := by
  field_simp

#print axioms support
#print axioms compare
#print axioms capacity
#print axioms cover
#print axioms matched
#print axioms loss
#print axioms excess
#print axioms fixed
#print axioms radix

end BOC.HeightStepTrace
