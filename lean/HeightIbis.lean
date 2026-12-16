import Mathlib

namespace BOC.HeightIbis

theorem scale (a s z : ℤ) (hs : 0 < s) : s*a ∣ s*z ↔ a ∣ z := by
  exact mul_dvd_mul_iff_left (ne_of_gt hs)

theorem sphere (a s x y z : ℤ) :
    (s*x)^2+(s*y)^2+(s*z)^2-(s*a)^2 = s^2*(x^2+y^2+z^2-a^2) := by ring

theorem inImage {K : Type} [Field K] (u y : K) :
    (∃ z, y = u*z) ↔ u ≠ 0 ∨ y = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact Or.inl hu
  · rintro (hu|rfl)
    · exact ⟨y/u, (mul_div_cancel₀ _ hu).symm⟩
    · exact ⟨0, by simp⟩

theorem threshold (j k t : ℕ) :
    j ≤ k+j*t ↔ j ≤ k ∨ 1 ≤ t := by
  by_cases h : t = 0
  · simp [h]
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr h
  have h1 := Nat.mul_le_mul_left j ht
  omega

theorem firstCoord {R : Type} [CommRing R] (a t u v : R) :
    (a ∣ t ∧ a ∣ t*u ∧ a ∣ t*v) ↔ a ∣ t :=
  ⟨And.left, fun h => ⟨h, dvd_mul_of_dvd_left h _, dvd_mul_of_dvd_left h _⟩⟩

theorem oneChange (b x : ℤ) (hb : 0 < b) (ho : Odd b)
    (he : (x+b)^2 = x^2) : False := by
  have h : b*(2*x+b) = 0 := by linear_combination he
  have := (mul_eq_zero.mp h).resolve_left (ne_of_gt hb)
  obtain ⟨z,hz⟩ := ho
  omega

theorem twoChanges (b x y : ℤ) (hb : 0 < b)
    (he : (x+b)^2+(y+b)^2 = x^2+y^2) : x+y = -b := by
  have h : (2*b)*(x+y+b) = 0 := by linear_combination he
  have := (mul_eq_zero.mp h).resolve_left (by positivity)
  omega

theorem nested (x y c : ℤ) (hx : x*x=x) (hy : y*y=y) (hxy : x*y=y)
    (hc : c*c=c) : (x-c*(x-y))^2 = x-c*(x-y) := by
  linear_combination (1-c)^2*hx + c^2*hy + 2*c*(1-c)*hxy + (x-y)*hc

theorem rose (x c : ℤ) (hx : x*x=x) (hc : c*c=c) :
    (x+c*(1-x))^2 = x+c*(1-x) := by
  linear_combination (1-c)^2*hx + (1-x)*hc

#print axioms scale
#print axioms sphere
#print axioms inImage
#print axioms threshold
#print axioms firstCoord
#print axioms oneChange
#print axioms twoChanges
#print axioms nested
#print axioms rose

end BOC.HeightIbis
