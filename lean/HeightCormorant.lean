import Mathlib

namespace BOC.HeightCormorant

theorem marked (x y p : ℕ) (hp : 2 < p) :
    let a := if p ∣ x then 1 else 0
    let b := if p ∣ y then 1 else 0
    ((a + b) % p = 0 ↔ ¬p ∣ x ∧ ¬p ∣ y) ∧
    (a % p = b % p ↔ (p ∣ x ↔ p ∣ y)) := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % p = 2 := Nat.mod_eq_of_lt hp
  by_cases hx : p ∣ x <;> by_cases hy : p ∣ y <;> simp [hx, hy, h1, h2]

theorem shared (x y p : ℕ) :
    (p ∣ x ↔ p ∣ y) ↔ (p ∣ x + y ∨ (¬p ∣ x ∧ ¬p ∣ y)) := by
  constructor
  · intro h
    by_cases hx : p ∣ x
    · exact Or.inl (dvd_add hx (h.mp hx))
    exact Or.inr ⟨hx, mt h.mpr hx⟩
  · rintro (h|⟨hx, hy⟩)
    · exact ⟨fun hx => (Nat.dvd_add_right hx).mp h, fun hy => (Nat.dvd_add_left hy).mp h⟩
    simp [hx, hy]

theorem remove (x y p : ℕ) :
    ((p ∣ x ↔ p ∣ y) ∧ ¬(p ∣ x ∧ p ∣ x+y)) ↔ (¬p ∣ x ∧ ¬p ∣ y) := by
  constructor
  · rintro ⟨h, g⟩
    have hx : ¬p ∣ x := fun ha => g ⟨ha, dvd_add ha (h.mp ha)⟩
    exact ⟨hx, mt h.mpr hx⟩
  rintro ⟨hx, hy⟩
  simp [hx, hy]

theorem split (z w : ℂ) :
    (z * star w).re - (z*w).re = 2 * z.im * w.im := by
  simp [Complex.mul_re]
  ring

theorem layer (a b : ℕ) :
    ((if a = b then 1 else 0) : ℕ) =
      (if a = 1 ∧ b = 1 then 1 else 0) +
      (if a = b ∧ a ≠ 1 then 1 else 0) := by
  split_ifs <;> omega

theorem residues (x y : ℕ) (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    (x+y) % 3 = 0 ↔ x % 3 ≠ y % 3 := by omega

theorem shifts (a b c : ℝ) :
    let d := a-(b+c)/2
    b = c → b-(c+a)/2 = -d/2 ∧ c-(a+b)/2 = -d/2 := by
  intro d h
  subst c
  constructor <;> dsimp [d] <;> ring

theorem tail (d X x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) (h : x*d ≤ 2*X) :
    x^2 ≤ 4*X^2/d^2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_self_le_mul_self (mul_nonneg hx hd.le) h]

#print axioms marked
#print axioms shared
#print axioms remove
#print axioms split
#print axioms layer
#print axioms residues
#print axioms shifts
#print axioms tail
end BOC.HeightCormorant
