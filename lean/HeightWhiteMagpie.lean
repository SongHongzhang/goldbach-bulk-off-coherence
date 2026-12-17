import Mathlib

namespace BOC.HeightWhiteMagpie

theorem primeConflict (p x : ℕ) (hp : 2 < p)
    (hx : p ∣ x) (hy : p ∣ x+2) : False := by
  have h : p ∣ 2 := by simpa using Nat.dvd_sub hy hx
  exact (not_lt.mpr (Nat.le_of_dvd (by decide) h)) hp

theorem orderConflict (m n d : ℕ) (h : m < n) (e : d = n)
    (hd : d ∣ m) (hm : 0 < m) : False := by
  have h' := Nat.le_of_dvd hm hd
  omega

theorem choose {R : Type*} [CommRing R] (a b g : R) (hg : g*g = g) :
    (1-g)*((1-g)*a+g*b) = (1-g)*a := by
  linear_combination (a-b)*hg

theorem multiply {R : Type*} [CommRing R] (a b c d : R)
    (h : 2*b+a*c = 1) (k : 2*d+a = 1) :
    2*(b+d-2*b*d)+a^2*c = 1 := by
  linear_combination a*h + (1-2*b)*k

theorem combine {R : Type*} [CommRing R] (u v c d : R)
    (h : u*c=1) (g : v*d=1) : u*v*(c*d)=1 := by
  rw [show u*v*(c*d)=u*c*(v*d) by ring, h, g, one_mul]

theorem scratch {R : Type*} [CommRing R] (a : R) : a-1*a=0 := by ring

theorem activate (a b : ℤ) (h : a + 2*b = 1) :
    2*b + a = 1 := by linarith

#print axioms primeConflict
#print axioms orderConflict
#print axioms choose
#print axioms multiply
#print axioms combine
#print axioms scratch
#print axioms activate

end BOC.HeightWhiteMagpie
