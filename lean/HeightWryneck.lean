import Mathlib

namespace BOC.HeightWryneck


theorem projection (q b e t r : ℝ) (h : q-b-e ≤ r) (hp : r-b ≤ t) :
    q-2*b-e ≤ t := by linarith

theorem slope (q : ℝ) : q/4-2*|q| ≤ min (q/2) (q/4) := by
  have := neg_le_abs q
  apply le_min <;> linarith [abs_nonneg q]

theorem paid (e z g s a c : ℝ)
    (he : e/4-2*z ≤ g) (h : g ≤ s-a+c) (ha : 0 ≤ a) :
    e ≤ 8*z+4*(s+c) := by linarith

theorem discarded (q b e t : ℝ) (hr : q-2*b-e ≤ t) (hu : t ≤ q-b)
    (hb : 0 ≤ b) : 0 ≤ q-t ∧ q-t ≤ 2*b+e := by constructor <;> linarith

theorem unequalRatio (u v z x y : ℝ) (hy : y = x*v/u) (hu : 0 < u)
    (hu' : z < u) (hv : 0 < v) (hx : 0 < x) :
    y*z < x*v := by
  rw [hy, div_mul_eq_mul_div]
  apply (div_lt_iff₀ hu).mpr
  exact mul_lt_mul_of_pos_left hu' (mul_pos hx hv)

theorem mixedDensity (w x r h z : ℝ) (hw : w ≠ 0) (hx : x ≠ 0)
    (hr : r ≠ 0) (hh : h ≠ 0) (hz : z ≠ 0) :
    (x*r^2/(w*h^2*z))/(x*r^4/(w*h^4*z^2)) = h^2*z/r^2 := by
  field_simp

theorem centerDensity (w x r h z : ℝ) (hw : w ≠ 0) (hx : x ≠ 0)
    (hr : r ≠ 0) (hh : h ≠ 0) (hz : z ≠ 0) :
    (x*r^2/(w*h*z))/(x*r^4/(w*h^2*z^2)) = h*z/r^2 := by
  field_simp

theorem blockCount (n bad cost low : ℝ) (hl : 0 < low)
    (hf : bad*low ≤ cost) (hc : 2*cost ≤ n*low) : 2*bad ≤ n := by
  apply le_of_mul_le_mul_right _ hl
  nlinarith

#print axioms projection
#print axioms slope
#print axioms paid
#print axioms discarded
#print axioms unequalRatio
#print axioms mixedDensity
#print axioms centerDensity
#print axioms blockCount
end BOC.HeightWryneck
