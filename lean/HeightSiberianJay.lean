import Mathlib

namespace BOC.HeightSiberianJay

theorem difference (b e : ℝ) :
    ((2*e)^2 - (b^2+(2*e-b)^2))/2 = b*(2*e-b) := by ring

theorem opposite (e : ℝ) :
    (2*e^2 - (2*e)^2)/2 = -e^2 := by ring

theorem cross (n x y p d : ℤ) (hd : d ∣ n-y-1)
    (h : d ∣ p-1) (k : ℤ) (hk : n-x=p*k) :
    d ∣ k+(x-y)-1 := by
  have u : d ∣ (p-1)*k := dvd_mul_of_dvd_left h k
  convert dvd_sub hd u using 1
  linear_combination -hk

theorem firstTerm (z : ℤ) (f : Polynomial ℤ) :
    (Polynomial.derivative ((Polynomial.X - Polynomial.C z)*f)).eval z =
      f.eval z := by
  simp [Polynomial.derivative_mul]

theorem gcdProduct (a b c d : ℕ) (ha : a ∣ c) (hb : b ∣ d) :
    a*b ∣ Nat.gcd (a*b) (c*d) :=
  Nat.dvd_gcd (dvd_refl _) (mul_dvd_mul ha hb)

theorem markedTail (d K σ : ℝ) (hd : 0 < d) (hk : 0 < K)
    (h : K ≤ d) (hs : 0 ≤ σ) :
    1/d ≤ K^(-σ) * (d^σ/d) := by
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hd, Real.rpow_neg hk.le,
    inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < K^σ), one_mul]
  exact Real.rpow_le_rpow hk.le h hs

theorem coloring (b u q : ℝ) (hb : 0 < b) (ha : b/4 ≤ u)
    (h : u ≤ b/8 + q*b) : 1/8 ≤ q := by
  apply le_of_mul_le_mul_right _ hb
  linarith

#print axioms difference
#print axioms opposite
#print axioms cross
#print axioms firstTerm
#print axioms gcdProduct
#print axioms markedTail
#print axioms coloring

end BOC.HeightSiberianJay
