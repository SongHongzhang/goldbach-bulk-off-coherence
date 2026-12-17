import Mathlib

namespace BOC.HeightSylph

theorem coarse (u : ℝ) (a : 49/100 ≤ u) (b : u ≤ 11/10) :
    (2/5)*(1+2*u)^2 ≤ 4*u := by
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem upper (u t : ℝ) (h : (1-t)^2 ≤ u)
    (ht : t ≤ 2/5) :
    t*(1-t)^2 ≤ 2/5*u := by
  exact mul_le_mul ht h (sq_nonneg _) (by norm_num)

theorem bounds (u w t : ℝ) (ht : t < 1) (hw : 0 < w)
    (a : t*w ≤ u) (b : u ≤ w) :
    0 ≤ (w-u)/(w*(1-t)) ∧ (w-u)/(w*(1-t)) ≤ 1 := by
  have hp := mul_pos hw (sub_pos.mpr ht)
  constructor
  · exact div_nonneg (sub_nonneg.mpr b) hp.le
  · rw [div_le_iff₀ hp]; linarith

theorem expected (w u t : ℝ) (hw : 0 < w) (ht : t < 1) :
    (1-(w-u)/(w*(1-t)))*w+((w-u)/(w*(1-t)))*(t*w)=u := by
  have h := sub_pos.mpr ht
  field_simp
  ring

theorem switched (t a : ℝ) :
    a*(1+t+t^2)-a*(3*t)=a*(1-t)^2 := by ring

theorem sameTag (i j c : ℝ) :
    (i*c+j*(1-c))-j = (i-j)*c := by ring

theorem normalize (h x : ℝ) (hp : 0 < h) :
    (5/2)*h^2*((2/5)*x/h)=h*x := by field_simp

#print axioms coarse
#print axioms upper
#print axioms bounds
#print axioms expected
#print axioms switched
#print axioms sameTag
#print axioms normalize

end BOC.HeightSylph
