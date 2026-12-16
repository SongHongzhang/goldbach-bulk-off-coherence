import Mathlib

namespace BOC.HeightWave

open Finset

theorem coprimeSide (p u v : ℕ) (hp : p.Prime) (h : u.Coprime v) (d : p ∣ u) :
    ¬p ∣ v := by
  intro e
  have w := Nat.dvd_gcd d e
  rw [h.gcd_eq_one] at w
  exact hp.not_dvd_one w

theorem damp (x y u v w X : ℝ) (h : u*x+v*y=w) :
    Real.exp (-(u*x)/X)*Real.exp (-(v*y)/X) = Real.exp (-w/X) := by
  rw [← Real.exp_add, ← h, neg_add, add_div]

theorem localFactor (p : ℝ) (hp : 2 < p) :
    (1-1/(p-1)^2) * ((p-1)/(p-2)) = 1+1/(p-1) := by
  have ha : p-1 ≠ 0 := by linarith
  have hb : p-2 ≠ 0 := by linarith
  field_simp
  ring

theorem fourth {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    (∑ i ∈ s, ‖a i * b i‖^2)^2 ≤ (∑ i ∈ s, ‖a i‖^4) * ∑ i ∈ s, ‖b i‖^4 := by
  have fourthPow (x : ℝ) : x^4 = (x^2)^2 := by ring
  simp only [norm_mul, mul_pow, fourthPow]
  exact sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖^2) (fun i => ‖b i‖^2)

theorem poleTail (X Q P : ℝ) (hq : 0 < Q) (hp : 0 < P) :
    X^2/Q^2 * (Q/P)^2 * X = X^3/P^2 := by
  field_simp

theorem mixed (a b c d : ℂ) :
    (a+b)*(c+d)-a*c = a*d+b*c+b*d := by ring

theorem exponents : (2:ℚ)+1/3 = 1+4*(1/3) ∧
    (3:ℚ)-2*(5/16) = 19/8 ∧ (7:ℚ)/3 < 19/8 := by norm_num

theorem select {ι : Type*} (s : Finset ι) (E : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ s, b ≤ |E i|) (hb : 0 ≤ b) :
    s.card * b^2 ≤ ∑ i ∈ s, E i ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => by
    simpa using pow_le_pow_left₀ hb (h i hi) 2

#print axioms coprimeSide
#print axioms damp
#print axioms localFactor
#print axioms fourth
#print axioms poleTail
#print axioms mixed
#print axioms exponents
#print axioms select

end BOC.HeightWave
