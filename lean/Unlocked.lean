import Mathlib

namespace BOC.Unlocked

theorem strip {d p r T : ℕ} (hd : d ≤ T) (hp : T < p) (h : p.Prime)
    (h0 : d ≠ 0) : d ∣ p*r ↔ d ∣ r := by
  have hnd : ¬p ∣ d := fun a => (not_le.mpr hp) (le_trans (Nat.le_of_dvd
    (Nat.pos_of_ne_zero h0) a) hd)
  have hc := (h.coprime_iff_not_dvd.mpr hnd).symm
  exact ⟨hc.dvd_of_dvd_mul_left, fun a => dvd_mul_of_dvd_right a p⟩

theorem axis (b δ x : ℝ) :
    (b-δ)*x + δ*(1*x + (0:ℝ)*(b+1)) = b*x := by ring

theorem mixed (u v δ : ℝ) :
    u*v + δ*(0*v + u*0) = u*v := by ring

theorem center (b δ : ℝ) :
    (b-δ)^2 + δ*((b-δ)+(b-δ)) = b^2-δ^2 := by ring

theorem other (b δ : ℝ) :
    (b-δ)^2 + δ*((b+1)+(b+1)) = b^2+δ^2+2*δ := by ring

theorem convex (a b c δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) : 0 ≤ a + δ*(b+c) := by positivity

theorem density (n p H W r : ℝ) (hn : 0 < n) (hp : 0 < p) :
    (1/p/W)*(H/(n/(4*p)))*r = 4*r*H/(n*W) := by
  by_cases hw : W = 0
  · simp [hw]
  field_simp

end BOC.Unlocked
#print axioms BOC.Unlocked.strip
#print axioms BOC.Unlocked.axis
#print axioms BOC.Unlocked.mixed
#print axioms BOC.Unlocked.center
#print axioms BOC.Unlocked.other
#print axioms BOC.Unlocked.convex
#print axioms BOC.Unlocked.density
