import Mathlib

namespace BOC.HeightHuia

theorem cost (g p : ℝ) (hb : p ≤ 1/2)
    (hg : 0 ≤ g) (h : g ≤ 2*p) : 0 ≤ g ∧ g ≤ 1 := by constructor <;> linarith

theorem shift (x s p : ℤ) (hx : ¬ p ∣ x - (-s)) : ¬ p ∣ x+s := by
  simpa using hx

theorem supply (total count bound base all : ℝ)
    (h : total ≤ count*bound + all*base)
    (h' : all*base + all*base ≤ total) :
    all*base ≤ count*bound := by linarith

theorem increment (b c g u v : ℝ) (h : b ≤ c-g) (k : c ≤ u)
    (hv : v ≤ g) : v ≤ max (u-b) 0 := by
  exact le_trans (by linarith : v ≤ u-b) (le_max_left _ _)

theorem crossing (s a h v f : ℝ) (hf : 0 < f) :
    ((s-2*a)*h*v/4)/(h*f/2)=(s-2*a)*v/(2*f) ∨ h=0 := by
  by_cases hh : h=0
  · exact Or.inr hh
  left
  field_simp
  ring

theorem scale (s a v m : ℝ) (h : 0 < v) (k : 0 < m) :
    (s-2*a)*v/(2*(v*m/2))=(s-2*a)/m := by field_simp

#print axioms cost
#print axioms shift
#print axioms supply
#print axioms increment
#print axioms crossing
#print axioms scale

end BOC.HeightHuia
