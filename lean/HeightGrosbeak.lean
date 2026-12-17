import Mathlib

namespace BOC.HeightGrosbeak

theorem projection (a t u : ℝ) (ht : t ≠ 1) :
    (a - (a - (1-t)*u))/(1-t) = u := by
  have h : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  field_simp
  ring

theorem subtractBlock (a b c d q r : ℝ) (h : a-b=q) (k : c-d=r) :
    b+c-(a+d)=r-q := by linarith

theorem cancel (s m k q b z : ℝ) (h : q=b+s*k) (j : z=s*(m+k)) :
    s*m-b=z-q := by rw [h,j]; ring

theorem normalization (h v m k : ℝ) (hh : 0 < h) (hv : 0 < v) :
    h*v^2*((m+k)/(h*v^2))=m+k := by field_simp

theorem center (a b x y u : ℝ) (h : a=u+x) (j : b=u+y) : a-b=x-y := by
  linarith

theorem gap (a b : ℝ) (ha : 513/1000 ≤ a) (hb : 3/2000 ≤ b) :
    4/(3*(3/2000))*a*b ≥ 2/3 + 13/750 := by
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem permit (s a q err : ℝ)
    (h : q ≥ -(s-a+1/2304)) (he : |err| ≤ 1/2304) :
    -(1:ℝ)/1152 ≤ s-a+q+err := by
  rw [abs_le] at he
  linarith

#print axioms projection
#print axioms subtractBlock
#print axioms cancel
#print axioms normalization
#print axioms center
#print axioms gap
#print axioms permit

end BOC.HeightGrosbeak
