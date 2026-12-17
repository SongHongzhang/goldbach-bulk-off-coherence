import Mathlib

namespace BOC.HeightPurplishJay

theorem nonzero {F : Type*} [Field F] (a b c : F)
    (hc : ∀ x : F, x^2 ≠ -c) (h : a ≠ 0 ∨ b ≠ 0) :
    a^2+c*b^2 ≠ 0 := by
  intro e
  by_cases hb : b = 0
  · rw [hb] at e
    have ha := h.resolve_right (not_not.mpr hb)
    simp [ha] at e
  apply hc (a/b)
  rw [div_pow, div_eq_iff (pow_ne_zero _ hb)]
  linear_combination e

theorem phase (x y a b c : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (a/x)^2+c*(b/y)^2 = (a^2*y^2+c*b^2*x^2)/(x*y)^2 := by
  field_simp

theorem gcdDrop (d n : ℕ) (h : d ∣ n) :
    d * (n/d) = n := Nat.mul_div_cancel' h

theorem singleton (p r s : ℕ) (hr : p ∣ r) (hs : ¬p ∣ s) :
    ¬p ∣ r+s := by
  intro h
  exact hs ((Nat.dvd_add_right hr).mp h)

theorem twice (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1+z‖^2 = 2+2*z.re := by
  rw [norm_add_sq_real, hz]
  simp
  ring

theorem degree (b n r : ℝ) :
    (4*n-2*b)+2*b+2*r = 4*n+2*r := by ring

theorem height (n r t : ℝ) (hn : 0 < n) (hr : 0 ≤ r) (ht : -n ≤ t) :
    -1/2 ≤ t/(2*n+r) := by
  rw [le_div_iff₀ (by linarith : 0 < 2*n+r)]
  linarith

#print axioms nonzero
#print axioms phase
#print axioms gcdDrop
#print axioms singleton
#print axioms twice
#print axioms degree
#print axioms height

end BOC.HeightPurplishJay
