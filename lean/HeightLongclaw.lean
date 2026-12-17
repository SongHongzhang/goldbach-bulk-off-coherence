import Mathlib

namespace BOC.HeightLongclaw

theorem jacobian (a b c : ℝ) :
    2*b*(3*c^2)-2*c*(3*b^2) - (2*a*(3*c^2)-2*c*(3*a^2)) +
      (2*a*(3*b^2)-2*b*(3*a^2)) = 6*(b-a)*(c-a)*(c-b) := by ring

theorem origin : 6*((2:ℝ)-1)*(3-1)*(3-2)=12 := by norm_num

theorem tagged (a b p : ℝ) : a+b-(a+p*b)=(1-p)*b := by ring

theorem second (x : ℝ) : 1-2*x+x^2=(1-x)^2 := by ring

theorem third (x : ℝ) : 1-3*x+3*x^2-x^3=(1-x)^3 := by ring

theorem near (a b e : ℝ) (ha : |a| ≤ 4) (hb : |b| ≤ 4) (h : |a-b| ≤ e) :
    |a^3-b^3| ≤ 48*e := by
  rw [show a^3-b^3=(a-b)*(a^2+a*b+b^2) by ring, abs_mul]
  have k : |a^2+a*b+b^2| ≤ 48 := by
    rw [abs_le] at ha hb ⊢
    constructor <;> nlinarith [sq_nonneg (a+b), sq_nonneg (a-b)]
  exact (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)).trans (le_of_eq (mul_comm _ _))

theorem transfer (a b c d f : ℝ) (h : a = b+c) :
    (a-d)-(b-f)=c-(d-f) := by rw [h]; ring

theorem scaled (v a r : ℝ) (ha : a ≠ 0) :
    (v+a*r-v)/a=r := by field_simp; ring

#print axioms jacobian
#print axioms origin
#print axioms tagged
#print axioms second
#print axioms third
#print axioms near
#print axioms transfer
#print axioms scaled

end BOC.HeightLongclaw
