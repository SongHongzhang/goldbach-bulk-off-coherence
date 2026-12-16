import Mathlib

namespace BOC.HeightDovekie

theorem splitSigns (x y u v : ℝ) :
    (1-x*u)*(1-y*v) = 1-x*u-y*v+(x*y)*(u*v) := by ring

theorem jacobiChange {F : Type*} [Field F] (x v : F) (hx : v-x ≠ 0) :
    (x/(v-x))*(v-x)^2 = x*(v-x) := by field_simp

theorem inverseChange {F : Type*} [Field F] (t v : F)
    (hv : v ≠ 0) (ht : 1+t ≠ 0) :
    (t*v/(1+t))/(v-t*v/(1+t)) = t := by
  have h : v-t*v/(1+t) = v/(1+t) := by field_simp; ring
  rw [h]
  field_simp

theorem divided (p : ℝ) (hp : 2 < p) :
    (p*(-1)/(p-1)^2)/(1-1/(p-1)^2) = -1/(p-2) := by
  have h1 : p-1 ≠ 0 := by linarith
  have h2 : p-2 ≠ 0 := by linarith
  have h3 : 1-1/(p-1)^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    field_simp at h
    nlinarith
  apply (div_eq_iff h3).mpr
  field_simp
  ring

theorem fixedPart (a n b k : ℕ) (hab : a ∣ b) :
    Nat.gcd a (n+b*k) = Nat.gcd a n := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.dvd_add_left
      (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left hab k))).mp
      (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_add (Nat.gcd_dvd_right _ _)
    (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left hab k)))

theorem onlyOneClass (d b k j : ℕ) (hb : Nat.Coprime d b)
    (h : d ∣ b*k-b*j) : d ∣ k-j := by
  rw [← Nat.mul_sub] at h
  exact hb.dvd_of_dvd_mul_left h

theorem signedBudget (xn xm yn ym en em : ℝ)
    (hn : xn = yn+en) (hm : xm = ym+em) :
    xn-xm-(yn-ym) = en-em := by rw [hn,hm]; ring

#print axioms splitSigns
#print axioms jacobiChange
#print axioms inverseChange
#print axioms divided
#print axioms fixedPart
#print axioms onlyOneClass
#print axioms signedBudget

end BOC.HeightDovekie
