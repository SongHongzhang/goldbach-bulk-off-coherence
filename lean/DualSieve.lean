import Mathlib

namespace BOC.DualSieve

theorem upper (f g : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ f*g := mul_nonneg hf hg

theorem lower (a b f g : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : (a ≤ 0 ∧ b ≤ 0) ∨ (a = 1 ∧ f = 1 ∧ b ≤ 0) ∨
      (b = 1 ∧ g = 1 ∧ a ≤ 0)) :
    a*g + f*b - f*g ≤ 0 := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hf',hb⟩ | ⟨hb,hg',ha⟩
  · exact sub_nonpos.mpr ((add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hg)
      (mul_nonpos_of_nonneg_of_nonpos hf hb)).trans (mul_nonneg hf hg))
  · rw [ha,hf']
    linarith
  · rw [hb,hg']
    linarith

theorem minor (c s w : ℝ) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (h : 1 ≤ c ∨ (c = 0 ∧ s = 1 ∧ 1 ≤ w)) : s-c*s-w ≤ 0 := by
  rcases h with a | ⟨a,b,d⟩
  · nlinarith
  · rw [a,b]
    linarith

theorem cancel (a b p : ℝ) (hp : p ≠ 1) :
    a*b + (-a)*((p-1)*b)/(p-1) = 0 := by
  have hh : p-1 ≠ 0 := sub_ne_zero.mpr hp
  field_simp
  ring

theorem band (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (hd : t ≠ s) :
    2/(s*(t-s)) = (2/t)*(1/s+1/(t-s)) := by
  have hp : t-s ≠ 0 := sub_ne_zero.mpr hd
  field_simp
  ring

theorem promote (b d g : ℝ) :
    (b-d)^2 + 2*d*(b+1+g) = b^2 + d^2 + 2*d + 2*d*g := by ring

theorem constants : (3:ℝ)^2 = 9 ∧ 2*(3:ℝ)*4 = 24 := by norm_num

end BOC.DualSieve
#print axioms BOC.DualSieve.upper
#print axioms BOC.DualSieve.lower
#print axioms BOC.DualSieve.minor
#print axioms BOC.DualSieve.cancel
#print axioms BOC.DualSieve.band
#print axioms BOC.DualSieve.promote
#print axioms BOC.DualSieve.constants
