import Mathlib

namespace BOC.HeightAkohekohe

theorem adjacent (d t a b c : ℤ) (ha : d ∣ t*a-c)
    (hb : d ∣ t*(a+1)-c) (hc : d ∣ b) :
    d ∣ t ∧ d ∣ c ∧ d ∣ b := by
  have h := dvd_sub hb ha
  ring_nf at h
  have e : d ∣ t := h
  have f := dvd_sub (dvd_mul_of_dvd_left e a) ha
  rw [sub_sub_cancel] at f
  exact ⟨e,f,hc⟩

theorem smaller (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*b ≤ c) : a^2 ≤ c ∨ b^2 ≤ c := by
  rcases le_total a b with g|g
  · left
    nlinarith
  · right
    nlinarith

theorem liftMod (a b c t u v : ℤ) (ha : a=t*u-c) (hb : b=t*v-c) :
    a-b=t*(u-v) := by rw [ha,hb]; ring

theorem primitive (x y g : ℤ) (h : IsCoprime x y) (ha : g ∣ x)
    (hb : g ∣ y) : g ∣ 1 := by
  obtain ⟨a,b,hh⟩ := h
  rw [← hh]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

theorem squareMass (x t : ℝ) (ht : t ≤ x) (hx : 0 ≤ x) :
    t*x ≤ x^2 := by nlinarith

theorem averageCount (r n y : ℝ) (hn : 0 < n) :
    r*(1+n/y)/n = r/n + r/y := by
  by_cases h : y = 0
  · simp [h]
  field_simp

#print axioms adjacent
#print axioms smaller
#print axioms liftMod
#print axioms primitive
#print axioms squareMass
#print axioms averageCount

end BOC.HeightAkohekohe
