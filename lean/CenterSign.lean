import Mathlib

namespace BOC.CenterSign

theorem integrand {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : |a-b| ≤ e) :
    |a^2 - b^2| ≤ 2*b*e+e^2 := by
  have he' := le_trans (abs_nonneg _) he
  calc
    |a^2 - b^2| = |a-b| * (a+b) := by
      rw [show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    _ ≤ e * (b+e+b) :=
      mul_le_mul he (by linarith [(abs_le.mp he).2]) (add_nonneg ha hb) he'
    _ = _ := by ring

theorem cutoff {x t : ℝ} (ht : 0 < t) :
    x - t^2*x/(x^2+t^2) = x^3/(x^2+t^2) := by
  have h : 0 < x^2+t^2 := by positivity
  field_simp
  ring

theorem distance {x y a b z : ℝ} (h : |x-y| ≤ a) (g : |y-z| ≤ b) :
    |x-z| ≤ a+b := by
  rw [show x-z=x-y+(y-z) by ring]
  exact (abs_add_le _ _).trans (add_le_add h g)

theorem parts {p m b d r t : ℝ}
    (ha : |p+m-2*b| ≤ r) (hs : |p-m-d| ≤ t) :
    |p-(b+d/2)| ≤ (r+t)/2 ∧ |m-(b-d/2)| ≤ (r+t)/2 := by
  rw [abs_le] at ha hs
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem transfer {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (a : X →ₗ[ℝ] X) (b : Y →ₗ[ℝ] Y)
    (r : X →ₗ[ℝ] Y) (v f : X) (g : Y)
    (ha : a (v-f) = f) (hb : b (r v-g) = g) :
    (g-r f) + b (g-r f) = b (r (v-f)) - r (a (v-f)) := by
  rw [map_sub] at hb
  rw [ha, map_sub, map_sub, map_sub]
  rw [show b (r v) = g + b g by exact sub_eq_iff_eq_add.mp hb]
  abel

end BOC.CenterSign
#print axioms BOC.CenterSign.integrand
#print axioms BOC.CenterSign.cutoff
#print axioms BOC.CenterSign.distance
#print axioms BOC.CenterSign.parts
#print axioms BOC.CenterSign.transfer
