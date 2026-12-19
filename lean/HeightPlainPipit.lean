import Mathlib

namespace BOC.HeightPlainPipit

theorem imaginary (a : ℂ) (h : star a = a⁻¹) :
    star (a⁻¹-a) = -(a⁻¹-a) := by
  rw [star_sub, star_inv₀, h, inv_inv]
  ring

theorem realPart (a : ℂ) (h : star a = a⁻¹) :
    star (a⁻¹+a) = a⁻¹+a := by
  rw [star_add, star_inv₀, h, inv_inv]
  ring

theorem orthogonal (a b : ℂ) (ha : star a = -a) (hb : star b = b) :
    (a+b)*star (a+b) = a*star a+b*star b := by
  rw [star_add,ha,hb]
  ring

theorem common (b s d l m u e : ℝ) (f g : ℝ)
    (hf : f=b-d+u+m+e) (hg : g=b-d+s) (hl : l=u+m-s) :
    f-g=l+e := by linarith

theorem integralScale (m b t : ℝ) (hm : m+b ≤ t) (ht : t ≤ m+b+2)
    (a c : ℝ) :
    m+max (b+a) c ≤ max (t+a) (m+c) ∧
    max (t+a) (m+c) ≤ m+max (b+a) c+2 := by
  rcases le_total (b+a) c with h|h
  · rw [max_eq_right h]; constructor
    · exact le_max_right _ _
    · exact max_le (by linarith) (by linarith)
  · rw [max_eq_left h]; constructor
    · exact le_max_of_le_left (by linarith)
    · exact max_le (by linarith) (by linarith)

theorem budget (w d h r : ℝ) (e : 0 ≤ h-(w-d)) (u : h ≤ w-r) :
    r ≤ d := by linarith

#print axioms imaginary
#print axioms realPart
#print axioms orthogonal
#print axioms common
#print axioms integralScale
#print axioms budget

end BOC.HeightPlainPipit
