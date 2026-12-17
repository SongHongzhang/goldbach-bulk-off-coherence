import Mathlib

namespace BOC.HeightAkiapolaau

theorem filterDegree (k : ℕ) (hk : 3 ≤ k) : (k-2)+2 = k := by omega

theorem oddStep (k : ℕ) (h : Odd k) (hk : 2 ≤ k) : Odd (k-2) := by
  obtain ⟨n, e⟩ := h
  exact ⟨n-1, by omega⟩

theorem cycle (z : ℂ) (k : ℕ) (h : z^k = -1) (hk : Odd k) (g : 2 ≤ k) :
    (z^(k-2))^k = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, h, (oddStep k hk g).neg_one_pow]

theorem powerDvd (a b g : ℤ) (n : ℕ) (ha : g ∣ a) (hb : g ∣ b) :
    g^n ∣ a^n-b^n := dvd_sub (pow_dvd_pow_of_dvd ha n) (pow_dvd_pow_of_dvd hb n)

theorem normalized (a b g : ℝ) (n : ℕ) :
    (a*g)^n-(b*g)^n = g^n*(a^n-b^n) := by
  rw [mul_pow, mul_pow]
  ring

theorem total (p s b : ℝ) :
    p*(s+b) + (1-p)*s = s+p*b := by ring

theorem lastFraction (k j : ℕ) :
    (k+1) * Nat.choose k j = (j+1) * Nat.choose (k+1) (j+1) := by
  rw [Nat.add_one_mul_choose_eq, mul_comm]

#print axioms filterDegree
#print axioms oddStep
#print axioms cycle
#print axioms powerDvd
#print axioms normalized
#print axioms total
#print axioms lastFraction

end BOC.HeightAkiapolaau
