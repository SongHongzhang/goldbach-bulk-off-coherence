import Mathlib

namespace BOC.HeightDwarfJay

theorem chain (p : ℕ) (f : ℕ → ℤ)
    (h : ∀ i, (p:ℤ)^(i+1) ∣ f (i+1)-f i)
    (a b : ℕ) (hab : a ≤ b) :
    (p:ℤ)^a ∣ f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b ha ih =>
    have e := dvd_trans (pow_dvd_pow (p:ℤ) (show a ≤ b+1 by omega)) (h b)
    convert dvd_add e ih using 1
    ring

theorem top (p : ℤ) (a : ℕ) (f g : ℤ) (h : p^a ∣ f-g) :
    p^a ∣ f ↔ p^a ∣ g := by
  constructor
  · intro u
    simpa using dvd_sub u h
  · intro u
    simpa using dvd_add h u

theorem firstDigit (p x : ℤ) (hp : p ≠ 0) (a : ℕ) :
    p^(a+1) ∣ p*x ↔ p^a ∣ x := by
  rw [pow_succ', mul_dvd_mul_iff_left hp]

theorem telescope (a : ℕ) :
    ∏ i ∈ Finset.range a, (1-1/((i:ℝ)+2)) = 1/((a:ℝ)+1) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ]
    field_simp
    ring

theorem productLoss (a b c d e : ℝ)
    (hb : 0 ≤ b) (hc : c ≤ 1) (he : 0 ≤ e)
    (h1 : a ≤ b+e) (h2 : c ≤ d+e) :
    a*c ≤ b*d+(1+b)*e ∨ c < 0 := by
  rcases lt_or_ge c 0 with h | h
  · exact Or.inr h
  left
  nlinarith [mul_le_mul_of_nonneg_right h1 h, mul_le_mul_of_nonneg_left h2 hb]

theorem repair (f w δ : ℝ) (hf : 0 ≤ f) (hw : |w| ≤ δ) :
    0 ≤ f+δ-w := by linarith [(abs_le.mp hw).2]

theorem correction {ι : Type*} [Fintype ι] (f r χ : ι → ℝ) (δ : ℝ)
    (hz : ∑ x, χ x = 0)
    (hw : ∑ x, r x * χ x = ∑ x, f x * χ x) :
    ∑ x, (f x+δ-r x)/(1+δ)*χ x = 0 := by
  simp_rw [div_mul_eq_mul_div, sub_mul, add_mul]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz, hw]
  simp

#print axioms chain
#print axioms top
#print axioms firstDigit
#print axioms telescope
#print axioms productLoss
#print axioms repair
#print axioms correction

end BOC.HeightDwarfJay
