import Mathlib

namespace BOC.HeightScrubJay

theorem progression (d l t u j : ℤ) (ht : d ∣ j+t*l) (hu : d ∣ j+u*l) :
    d ∣ (t-u)*l := by
  convert dvd_sub ht hu using 1
  ring

theorem oneHit (d l t u j M : ℤ) (ht : d ∣ j+t*l) (hu : d ∣ j+u*l)
    (ht₁ : 1 ≤ t) (hu₁ : 1 ≤ u) (ht₂ : t ≤ M) (hu₂ : u ≤ M)
    (h : ∀ k : ℤ, 0 < k → k ≤ M → ¬ d ∣ k*l) : t = u := by
  rcases lt_trichotomy t u with a|a|a
  · exact False.elim (h (u-t) (by omega) (by omega) (progression d l u t j hu ht))
  · exact a
  · exact False.elim (h (t-u) (by omega) (by omega) (progression d l t u j ht hu))

theorem phase (r : ℕ) (a : ZMod r) (m l t : ℕ) (hl : a^l=1) :
    a^(m+t*l)=a^m := by
  rw [pow_add, mul_comm t, pow_mul, hl, one_pow, mul_one]

theorem polynomial (r : ℕ) (f : Polynomial (ZMod r)) (a : ZMod r)
    (m l t : ℕ) (hl : a^l=1) :
    f.eval (a^(m+t*l)) = f.eval (a^m) := by
  rw [phase r a m l t hl]

theorem tail (s R t : ℝ) (ht : 0 ≤ t) (hs : 0 < s) (hr : 0 < R)
    (h : R ≤ s) : 1/s ≤ R^(-t)*(s^t/s) := by
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hs, Real.rpow_neg hr.le,
    inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < R^t), one_mul]
  exact Real.rpow_le_rpow hr.le h ht

theorem direction (q h c r p m s : ℝ) :
    (c/h*(p-s)+r-q)-(c/h*(p-m)+r-q)=c/h*(m-s) := by ring

theorem gain (c H V n X T A : ℝ) (hX : X ≠ 0) (hn : n ≠ 0) (ht : T ≠ 0)
    (hH : H ≠ 0) (hc : c=H^2*X/(n*T)) :
    c*(n*T*V/(2*X*H)*A)=H*V*A/2 := by
  rw [hc]
  field_simp

#print axioms progression
#print axioms oneHit
#print axioms phase
#print axioms polynomial
#print axioms tail
#print axioms direction
#print axioms gain

end BOC.HeightScrubJay
