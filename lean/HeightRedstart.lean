import Mathlib

namespace BOC.HeightRedstart

open Polynomial

def wilson (t : ℕ) : ℕ := Nat.factorial (t-1) + 1

theorem wilsonPrime (p : ℕ) (hp : p.Prime) : p ∣ wilson p := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold wilson
  rw [Nat.cast_add, Nat.cast_one, (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp]
  exact neg_add_cancel _

theorem properFactor (p t : ℕ) (hp : p.Prime) (h : p < t) :
    ¬ p ∣ wilson t := by
  have h₁ : p ∣ Nat.factorial (t-1) := Nat.dvd_factorial hp.pos (by omega)
  intro hd
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right h₁).mp hd))

theorem placeTest (p t : ℕ) (hp : p.Prime) (ht : 0 < t) :
    p ∣ t ∧ p ∣ wilson t ↔ p = t := by
  constructor
  · rintro ⟨hd, hw⟩
    have hu := Nat.le_of_dvd ht hd
    by_contra he
    exact properFactor p t hp (lt_of_le_of_ne hu he) hw
  · rintro rfl
    exact ⟨dvd_refl _, wilsonPrime _ hp⟩

theorem wilsonGcd (t : ℕ) (ht : 0 < t) :
    Nat.gcd t (wilson t) = if t.Prime then t else 1 := by
  split_ifs with h
  · exact Nat.gcd_eq_left (wilsonPrime _ h)
  · by_contra he
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    have hpt := (placeTest p t hp ht).mp (Nat.dvd_gcd_iff.mp hd)
    exact h (hpt ▸ hp)

theorem coefficientTest {K : Type*} [Field K] (x y a b : K) :
    x*y = 0 ∧ x*b + y*a = 0 ∧ a*b = 0 ↔
    (x = 0 ∧ a = 0) ∨ (y = 0 ∧ b = 0) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    rcases mul_eq_zero.mp h₁ with h|h <;> rcases mul_eq_zero.mp h₃ with k|k <;>
      simp_all [mul_eq_zero, or_comm]
  · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩) <;> simp

theorem productContent (p q : ℤ[X]) :
    (p*q).content = p.content*q.content := content_mul

theorem productRow (x y a b : ℤ) :
    (C x + C a*X)*(C y + C b*X) =
      C (x*y) + C (x*b+y*a)*X + C (a*b)*X^2 := by
  simp only [map_add, map_mul]
  ring

theorem properExponent (k p : ℕ) (hk : 1 < k) (h : p*k ≤ p^2)
    (hp : 0 < p) (hne : p*k ≠ p^2) : ¬ (p-1) ∣ (k-1) := by
  have hm : p*k < p*p := by rw [← sq]; exact lt_of_le_of_ne h hne
  have hlt : k < p := (mul_lt_mul_iff_right₀ hp).mp hm
  intro hd
  have := Nat.le_of_dvd (by omega : 0 < k-1) hd
  omega

theorem twoMixtures (m p : ℝ) :
    (m/p)^2 = m^2/p^2 := div_pow _ _ _

theorem diagonalCost (x y : ℝ) :
    ((x+y)^2 - x^2 - y^2)/2 = x*y := by ring

noncomputable def row (t : ℕ) : ℤ[X] := C (t : ℤ) + C (wilson t : ℤ) * X

def tag (t : ℕ) : ℤ := if t.Prime then (t : ℤ) else 1

theorem rowContent (t : ℕ) (ht : 0 < t) :
    (row t).content ∣ tag t ∧ tag t ∣ (row t).content := by
  have he : tag t = (Nat.gcd t (wilson t) : ℤ) := by
    rw [wilsonGcd t ht]
    by_cases h : t.Prime <;> simp [tag, h]
  rw [he]
  constructor
  · have h₀ : (row t).content ∣ (t : ℤ) := by
      simpa [row] using (content_dvd_coeff (p := row t) 0)
    have h₁ : (row t).content ∣ (wilson t : ℤ) := by
      simpa [row] using (content_dvd_coeff (p := row t) 1)
    rw [Nat.gcd_eq_gcd_ab]
    exact dvd_add (dvd_mul_of_dvd_left h₀ _) (dvd_mul_of_dvd_left h₁ _)
  · rw [dvd_content_iff_C_dvd]
    exact dvd_add (map_dvd C (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))
      (dvd_mul_of_dvd_left (map_dvd C (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))) _)

theorem exactRow (y s : ℕ) (hy : 0 < y) (hs : 0 < s) (d : ℤ) :
    d ∣ (row y * row s).content ↔ d ∣ tag y * tag s := by
  rw [productContent]
  have a := rowContent y hy
  have b := rowContent s hs
  exact ⟨fun h => h.trans (mul_dvd_mul a.1 b.1), fun h => h.trans (mul_dvd_mul a.2 b.2)⟩

#print axioms wilsonPrime
#print axioms properFactor
#print axioms placeTest
#print axioms wilsonGcd
#print axioms coefficientTest
#print axioms productContent
#print axioms productRow
#print axioms properExponent
#print axioms twoMixtures
#print axioms diagonalCost
#print axioms rowContent
#print axioms exactRow

end BOC.HeightRedstart
