import Mathlib

namespace BOC.HeightBarbthroat


theorem projection (a r e l k : ℝ) (h : a-e ≤ r) (h' : r-l ≤ k) :
    a ≤ e+l+k := by linarith

theorem oneSided (z e : ℝ) (he : 0 ≤ e) :
    e/4-2*|z| ≤ min ((e+4*z)/2) ((e+4*z)/4) := by
  apply le_min <;> linarith [neg_le_abs z, abs_nonneg z]

theorem normBound (g e z s b : ℝ) (hl : e/4-2*z ≤ g)
    (hu : g ≤ s+b) : e ≤ 4*(s+b)+8*z := by linarith

theorem localRank (p q a b t h : ℝ)
    (hf : p-q = h) (ht : t = a-b) :
    (p+q)-2*(p-a+b)=2*t-h := by linarith

theorem fourPoints (w x r h k : ℝ) (hw : w ≠ 0) (hx : x ≠ 0)
    (hr : r ≠ 0) (hh : h ≠ 0) :
    h^2/x * (w*h/r^2) * (k*x*r^4/(w*h^6)) = k*r^2/h^3 := by
  field_simp

theorem triplePoints (w x r h : ℝ) (hw : w ≠ 0) (hx : x ≠ 0)
    (hr : r ≠ 0) (hh : h ≠ 0) :
    h^2/x * (w*h/r^2) * (x*r^3/(w*h^5)) = r/h^2 := by
  field_simp

theorem greedy (t u d : ℝ) (ht : 0 < t) (hu : 0 < u) (hd : 0 < d)
    (h : t^2 ≤ (t-u)*d) :
    1/t + 1/d ≤ 1/u := by
  have hv : u ≤ t := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_left (le_trans (sq_nonneg t) h) hd
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hv ht.le]

theorem countCost (w x r h k : ℝ) (hw : w ≠ 0) (hx : x ≠ 0)
    (hr : r ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) :
    h^2/x * (w*h/r^2) * (x/w) / k = h^3/(r^2*k) := by
  field_simp

theorem loss (a b p q t d : ℝ)
    (h : d = min (p-a) (q-b)) (ha : t ≤ a) (hb : t ≤ b) :
    (p+q+3*(p-a+b)-d-t) - (p+q+3*(p-a+b)-min (p-a) (q-b)-min a b)
      = min a b-t ∧ 0 ≤ min a b-t := by
  exact ⟨by linarith, sub_nonneg.mpr (le_min ha hb)⟩

#print axioms projection
#print axioms oneSided
#print axioms normBound
#print axioms localRank
#print axioms fourPoints
#print axioms triplePoints
#print axioms greedy
#print axioms countCost
#print axioms loss
end BOC.HeightBarbthroat
