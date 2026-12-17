import Mathlib

namespace BOC.HeightBandedJay

theorem short (y R a b : ℤ) (hy : 3*R < y)
    (ha : y-R ≤ a) (hb : b ≤ y+R) : b < 2*a := by omega

theorem lift (p u v t : ℤ) (hp : p ≠ 0)
    (h : p ∣ u) (he : v = u + p + p^2*t) :
    v / p = u / p + 1 + p*t := by
  obtain ⟨k,rfl⟩ := h
  rw [he, show p*k+p+p^2*t=p*(k+1+p*t) by ring,
    Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp]

theorem count (p q u r : ℝ) (hp : 1 < p) (hr : 0 < r) :
    (p-1)*u*((q-1)/(p-1))/r = u*(q-1)/r := by
  have hh : p-1 ≠ 0 := by linarith
  field_simp

theorem contraction (a t : ℝ) (ha : 1 ≤ a) (ht : 1/4 ≤ t) :
    (1-t)*(a-1)+t*(a/2-1) ≤ 7/8*(a-1) := by nlinarith

theorem iterateBound (f : ℕ → ℝ) (h : ∀ i, f (i+1) ≤ 7/8*f i)
    (k : ℕ) : f k ≤ (7/8)^k*f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact (h k).trans (by nlinarith)

theorem collision {p u : ℕ} (hp : p.Prime) (hu : 1 < u)
    (a : ZMod p) :
    a^(p*u) = a^(p^2*u) ∧ p*u ≠ p^2*u := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rw [pow_mul, pow_mul a (p^2), pow_two p, pow_mul a p p,
        ZMod.pow_card, ZMod.pow_card]
  · intro e
    have he := Nat.eq_of_mul_eq_mul_right (show 0 < u by omega) e
    nlinarith [hp.two_le]

#print axioms short
#print axioms lift
#print axioms count
#print axioms contraction
#print axioms iterateBound
#print axioms collision

end BOC.HeightBandedJay
