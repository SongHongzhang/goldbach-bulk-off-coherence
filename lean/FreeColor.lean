import Mathlib

noncomputable section
namespace BOC.FreeColor

theorem free (x y : ℝ) :
    (min x y + x + y)/3 = (x+y)/2 - |x-y|/6 := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem cut (x : ℝ) (h : x = 0 ∨ x = 1) :
    (0-x)^2+(x-1)^2+(1-0:ℝ)^2 = 2 := by
  rcases h with h|h <;> rw [h] <;> norm_num

theorem diameter {u v w : ℝ} (hu : u ≤ v) (hw : v ≤ w) :
    (u-v)^2+(v-w)^2+(w-u)^2 ≤ 2*(w-u)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hw)]

theorem stable {u w m M b r : ℝ}
    (hu : 0 ≤ u) (hw : w ≤ 1) (huw : u ≤ w)
    (hm : m ≤ u+1) (hM : w ≤ M)
    (h1 : b-m ≤ r) (h2 : M-b ≤ r) :
    (b-1)^2 ≤ 2*(1-(w-u)^2)+2*r^2 := by
  have he : |b-1| ≤ 1-(w-u)+r := by
    rw [abs_le]
    constructor <;> linarith
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h
  nlinarith [sq_nonneg (1-(w-u)-r),
    mul_nonneg (sub_nonneg.mpr huw) (show 0 ≤ 1-(w-u) by linarith)]

theorem penalty (x y : ℝ) :
    x*y/2 = -(x^2+y^2)/4+(x+y)^2/4 := by ring

theorem tv {x y g : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1) :
    -max (y-x) 0 ≤ g*(x-y) := by
  obtain ⟨h0,h1⟩ := hg
  rcases le_total x y with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simpa using mul_nonneg h0 (sub_nonneg.mpr h)

theorem absorb (c m d : ℝ) :
    m*c*d - m^2*d^2 ≤ c^2/4 := by nlinarith [sq_nonneg (m*d-c/2)]

end BOC.FreeColor
#print axioms BOC.FreeColor.free
#print axioms BOC.FreeColor.cut
#print axioms BOC.FreeColor.diameter
#print axioms BOC.FreeColor.stable
#print axioms BOC.FreeColor.penalty
#print axioms BOC.FreeColor.tv
#print axioms BOC.FreeColor.absorb
