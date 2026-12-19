import Mathlib

namespace BOC.HeightBuffPipit

theorem adv (u v c s a b e : ℝ) (hc : |u-c| ≤ e) (hs : |v-s| ≤ e)
    (h : s ≤ b+c) : |max (a+b+u) (a+v)-(a+b+c)| ≤ e := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hc
  obtain ⟨_,h₃⟩ := abs_le.mp hs
  apply abs_le.mpr
  constructor
  · linarith [le_max_left (a+b+u) (a+v)]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)

theorem strictGap (c s u : ℝ) (hc : c ≤ u) (hs : 0 ≤ s) :
    c < u+1+s := by linarith

theorem totals (a b c d s m g : ℝ) (h : a=b+c+d-s-m)
    (k : c+d=g) : a-b=g-s-m := by linarith

theorem need (b c s : ℝ) : s-c ≤ b+max 0 (s-c-b) := by
  linarith [le_max_right (0:ℝ) (s-c-b)]

theorem combined (a b c s : ℝ) (ha' : 0 ≤ a) (hb : 0 ≤ b) :
    s ≤ a+b+max 0 (s-c-b)+min c s := by
  rcases le_total c s with h|h
  · rw [min_eq_left h]
    linarith [need b c s]
  · rw [min_eq_right h]
    linarith [le_max_left (0:ℝ) (s-c-b)]

theorem localDiagonal (p : ℝ) (hp : 1 < p) :
    ((1-p)/(p-1))^2/p+(1-1/p)*(1/(p-1))^2=1/(p-1) := by
  have : 0 < p-1 := by linarith
  have : 0 < p := by linarith
  field_simp
  ring

theorem dual (a b x : ℝ) (hx : 0 ≤ x) (hb : a ≤ b) : a*x ≤ b*x :=
  mul_le_mul_of_nonneg_right hb hx

#print axioms adv
#print axioms strictGap
#print axioms totals
#print axioms need
#print axioms combined
#print axioms localDiagonal
#print axioms dual

end BOC.HeightBuffPipit
