import Mathlib

namespace BOC.HeightJackdaw

theorem star (t b : ℕ) (p : ℕ) (hp : p = 0 ∨ p = 1) :
    t - (1-p)*min t b = p*t + (1-p)*(t-b) := by
  rcases hp with rfl|rfl <;> simp
  omega

theorem splitBlock {R : Type*} [CommRing R] (a c u v : R) (h : 2*u+a*v=1) :
    (2*c)*u+(a*c)*v=c := by linear_combination c*h

theorem liftCorrection {R : Type*} [CommRing R] (x y a : R) (h : x-y=2*a) :
    x + 2*(-a) = y := by linear_combination h

theorem growth (t b j : ℕ) (h : b ≤ t) :
    (t-b)*(b-j)^j ≤ t.descFactorial (j+1) := by
  rw [Nat.descFactorial_succ]
  have hpow : (b-j)^j ≤ t.descFactorial j := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (t-i)]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : b-(i+1) ≤ b-i) i).trans ih)
        (by omega)
  by_cases e : j ≤ b
  · exact Nat.mul_le_mul (by omega) hpow
  · rw [show b-j=0 by omega, zero_pow (by omega : j ≠ 0), mul_zero]
    omega

theorem density (g h : ℚ) (hg : g ≠ 0) (hh : h ≠ 0) (he : h*(1-g)=g) :
    1/g = 1 + 1/h := by
  field_simp
  linear_combination he

theorem moment {ι : Type*} (s : Finset ι) (t : ι → ℕ) (b j : ℕ) :
    (∑ i ∈ s, (t i-b))*(b-j)^j ≤ ∑ i ∈ s, (t i).descFactorial (j+1) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : b ≤ t i
  · exact growth _ _ _ h
  · simp [Nat.sub_eq_zero_of_le (by omega : t i ≤ b)]

theorem recover (r A D loss : ℝ) :
    (r+2*A-(r+2*(A-D+loss)))/2 = D-loss := by ring

theorem budget (r A D loss R M n : ℝ) (hl : 0 ≤ loss)
    (h : r+2*(A-D+loss) ≤ r+2*A-2*R*(M-n/2304)) :
    R*(M-n/2304) ≤ D := by linarith

#print axioms star
#print axioms splitBlock
#print axioms liftCorrection
#print axioms growth
#print axioms density
#print axioms moment
#print axioms recover
#print axioms budget

end BOC.HeightJackdaw
