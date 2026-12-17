import Mathlib

namespace BOC.HeightCrestedTit

theorem twoFactors (a b c w x : ℕ) (ha : w < a) (hb : w < b) (hc : w < c)
    (hx : x ≤ w^3) : x < a*b*c := by
  calc
    x ≤ w^3 := hx
    _ < (w+1)^3 := by nlinarith
    _ ≤ a*b*c := by
      rw [show (w+1)^3 = (w+1)*(w+1)*(w+1) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

theorem density (h s d : ℝ) (hh : h ≠ 0) :
    (4*(s+2*d)/h^2)/2 = 2*s/h^2 + 4*d/h^2 := by
  field_simp; ring

theorem recover (h v s d : ℝ) (hh : h ≠ 0) :
    h*(s*v*(h/2)*(4*d/h^2)) = 2*s*v*d := by
  field_simp; ring

theorem collision (b f : ℝ) (hf : 0 ≤ f) (h : b = 0 ∨ 1 ≤ b)
    : min b f ≤ b*f := by
  rcases h with h | h
  · simp [h, hf]
  · exact (min_le_right _ _).trans (by nlinarith)

theorem selectPos (t : ℝ) (e : ℝ) (he : 0 ≤ e) (hj : e ≤ 1) :
    -max (-t) 0 ≤ e*t ∧ e*t ≤ max t 0 := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; constructor <;> nlinarith
  · rw [max_eq_left h, max_eq_right (by linarith)]; constructor <;> nlinarith

theorem orient (s a v d : ℝ) : 2*s*v*d-2*a*v*d=2*(s-a)*v*d := by ring

#print axioms twoFactors
#print axioms density
#print axioms recover
#print axioms collision
#print axioms selectPos
#print axioms orient

end BOC.HeightCrestedTit
