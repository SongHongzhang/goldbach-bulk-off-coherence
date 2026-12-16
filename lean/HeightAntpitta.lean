import Mathlib

namespace BOC.HeightAntpitta


theorem count (p q n a b : ℝ) (hn : n=p+q) :
    n-(p-a+b)=q+a-b := by linarith

theorem bothSides (p q a b u : ℝ) (hp : 2*u ≤ p) (hq : 2*u ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ u) :
    u ≤ min (p-a+b) (q+a-b) := by
  apply le_min <;> linarith

theorem colorRatio (w x r h z p : ℝ) (hw : w ≠ 0) (hx : x ≠ 0)
    (hr : r ≠ 0) (hh : h ≠ 0) (hz : z ≠ 0) (hp : p ≠ 0) :
    (p*x*r^2/(w*h*z))/(p^2*x*r^4/(w*h^2*z^2)) = h*z/(p*r^2) := by
  field_simp

theorem samples (w x r h z p : ℝ) (hw : w ≠ 0) (hx : x ≠ 0)
    (hr : r ≠ 0) (hh : h ≠ 0) (hz : z ≠ 0) (hp : p ≠ 0) :
    (x/w)/(p*x*r^2/(w*h*z)) = h*z/(p*r^2) := by
  field_simp

theorem amplification (h z r d : ℝ)
    (hr : r ≠ 0) (hh : h ≠ 0) (hd : d ≠ 0) :
    h * (1/h * (h*z/r^2)/d) = 1/h * (h^2*z/r^2)/d := by
  field_simp

theorem gap (n t e m : ℝ) (ht : m-t ≤ e) :
    (n- t) - (n-m) ≤ e := by linarith

theorem inverseControl (a b e : ℝ) (ha : a ≤ b) (hb : b-a ≤ e) :
    0 ≤ min (b/2) (b/4) - min (a/2) (a/4) ∧
    min (b/2) (b/4) - min (a/2) (a/4) ≤ e/2 := by
  constructor
  · exact sub_nonneg.mpr (min_le_min (by linarith) (by linarith))
  · rcases le_total (a/2) (a/4) with h|h
    · rw [min_eq_left h]
      linarith [min_le_left (b/2) (b/4)]
    · rw [min_eq_right h]
      linarith [min_le_right (b/2) (b/4)]

theorem relativeLoss (h z s : ℝ) (hh : h ≠ 0) (hz : z ≠ 0) :
    (h*s/z)/h=s/z := by field_simp

theorem exponentCost (h z r l : ℝ) (hr : r ≠ 0) :
    (h^2*z/r^2)*r^2*l=h^2*z*l := by field_simp

#print axioms count
#print axioms bothSides
#print axioms colorRatio
#print axioms samples
#print axioms amplification
#print axioms gap
#print axioms inverseControl
#print axioms relativeLoss
#print axioms exponentCost
end BOC.HeightAntpitta
