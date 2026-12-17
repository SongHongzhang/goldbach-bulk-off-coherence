import Mathlib

namespace BOC.HeightButtonquail

theorem low (a b t l h : ℝ) (ha : a ≥ (h-t)*l)
    (hb : b ≤ (h-2*t)*l) : t*l ≤ a-b := by linarith

theorem high (a b t l h k : ℝ) (ha : a ≤ (h+t)*l)
    (hb : (h-k*t)*l ≤ b) : a-b ≤ (1+k)*t*l := by linarith

theorem restore (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ b) :
    0 ≤ a/b ∧ a/b ≤ 1 ∧ -a + a/b*b = 0 := by
  refine ⟨div_nonneg ha hb.le, (div_le_one hb).mpr h, ?_⟩
  rw [div_mul_cancel₀ a hb.ne', neg_add_cancel]

theorem scale (x m h e : ℝ) (hx : h/2*x ≤ e)
    (he : e ≤ m) (hh : 0 < h) : x ≤ 2*m/h := by
  rw [le_div_iff₀ hh]; nlinarith

theorem flow (a b t : ℝ) (hab : a ≤ b) (ht : 0 ≤ t) (hk : t ≤ 1) :
    a ≤ a+t*(b-a) ∧ a+t*(b-a) ≤ b := by constructor <;> nlinarith

theorem cancel (f p g r : ℝ) :
    (g-r)^2+2*f*(g-r)-(g^2+2*f*g) =
    ((p+r)^2-p^2)-2*(p+g+f)*r := by ring

theorem ratio (a c k h : ℝ)
    (hh : 0 < h) :
    (a*c/(k*h))*h = a*c/k := by field_simp

#print axioms low
#print axioms high
#print axioms restore
#print axioms scale
#print axioms flow
#print axioms cancel
#print axioms ratio

end BOC.HeightButtonquail
