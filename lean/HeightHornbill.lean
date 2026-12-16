import Mathlib
namespace BOC.HeightHornbill
open Finset

theorem twoConductors {d e l : ℕ} (hd : d ∣ l) (he : e ∣ l) (hl : 0 < l) :
    d * e ≤ l^2 := by
  rw [sq]
  exact Nat.mul_le_mul (Nat.le_of_dvd hl hd) (Nat.le_of_dvd hl he)

theorem multiples (d e L : ℕ) (hl : 0 < L) (hd : d ∣ L) (he : e ∣ L)
    (k : ℝ) (hk : 0 < k) :
    Real.sqrt ((d:ℝ)*e)/(L*k) ≤ 1/k := by
  have h : (d:ℝ)*e ≤ (L:ℝ)^2 := by exact_mod_cast twoConductors hd he hl
  have u := Real.sqrt_le_iff.mpr (And.intro (Nat.cast_nonneg L) h)
  rw [div_le_div_iff₀ (by positivity) hk, one_mul]
  gcongr

theorem doubleHit {q g d : ℕ} (hd : d ∣ q / Nat.gcd q g) :
    Nat.gcd q g * d ∣ q := by
  have h := Nat.mul_dvd_mul_left (Nat.gcd q g) hd
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left q g)] at h

theorem common {a b d u v : ℕ} (hd : d ∣ a * u) (he : d ∣ b * v)
    (h : a.Coprime b) (hu : u ∣ v) : d ∣ v := by
  have k : d ∣ a*v := hd.trans (Nat.mul_dvd_mul_left a hu)
  have m := Nat.dvd_gcd k he
  rwa [Nat.gcd_mul_right, h.gcd_eq_one, one_mul] at m

theorem both {a b q d : ℕ} (h : a.Coprime b)
    (ha : Nat.gcd q a * d ∣ q) (hb : Nat.gcd q b * d ∣ q) :
    Nat.gcd q a * Nat.gcd q b * d ∣ q := by
  have c : (Nat.gcd q a).Coprime (Nat.gcd q b) :=
    (h.coprime_dvd_left (Nat.gcd_dvd_right q a)).coprime_dvd_right (Nat.gcd_dvd_right q b)
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  by_cases hd : d=0
  · simp [hd] at hu
    simp [hu]
  have j : Nat.gcd q a * u = Nat.gcd q b * v := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd)
    linear_combination hu.symm.trans hv
  have w := c.mul_dvd_of_dvd_of_dvd (dvd_mul_right (Nat.gcd q a) u)
    (show Nat.gcd q b ∣ Nat.gcd q a * u by rw [j]; exact dvd_mul_right _ _)
  convert Nat.mul_dvd_mul_right w d using 1
  rw [mul_right_comm, ← hu]

theorem localFactor (p : ℝ) (h : 1 < p) :
    1+p*p/(p*p-p) ≤ 2*(1+1/(p-1)) := by
  have h1 : 0 < p*p-p := by nlinarith
  have h2 : 0 < p-1 := by linarith
  field_simp
  nlinarith

theorem band (j : ℕ) (A B : ℝ) (h : 4*A ≤ B) (ha : 0 ≤ A) :
    (j+2:ℝ)*A-(j+1:ℝ)*B ≤ -(j+1:ℝ)*B/2 := by
  nlinarith [show 0 ≤ (j:ℝ) by positivity]

theorem weight (q x y : ℝ) (hq : 0 < q) :
    q * (x/q) * (y/q) = x*y/q := by field_simp

theorem window (L E I : ℝ) (hl : 0 < L) (h : (L/2)^2*I ≤ L^2*E) :
    I ≤ 4*E := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  linarith

#print axioms twoConductors
#print axioms multiples
#print axioms doubleHit
#print axioms common
#print axioms both
#print axioms localFactor
#print axioms band
#print axioms weight
#print axioms window
end BOC.HeightHornbill
