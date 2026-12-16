import Mathlib

namespace BOC.HeightTri

open Finset

theorem twoEnds (x y u v : ℤ) :
    u * (y - x) + v * (x - y) = (u - v) * (y - x) := by ring

theorem balanced (x y : ℤ) :
    (1 + (y - x)) + (1 + (x - y)) = 2 ∧
    (1 - (y - x)) + (1 - (x - y)) = 2 := by constructor <;> ring

theorem divisible (w q : ℕ) (hq : q ≤ w) (he : w % 3 = q % 3) : 3 ∣ w - q := by
  omega

theorem blocked (w q : ℕ) (hq : q + 3 < w) (he : w % 3 = q % 3) :
    ¬ Nat.Prime (w - q) := by
  intro h
  rcases (Nat.dvd_prime h).mp (divisible w q (by omega) he) with e|e <;> omega

theorem localAvg (t l a b : ℝ) :
    ((t + 3/4*l*(a+b) - 3/2*l*a) + (t + 3/4*l*(a+b) - 3/2*l*b))/2 = t := by ring

theorem telescoping {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (h : ∑ i ∈ s, w i = 1) (x : ℝ) :
    ∑ i ∈ s, w i * (x - f i) = x - ∑ i ∈ s, w i * f i := by
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, h, one_mul]

theorem label (p t a B D N c : ℝ) (hB : B ≠ 0) (hc : c ≠ 0) :
    (N/c * (p - t/D) + N/(c*B) * (B/D*t-a))/2 = N/(2*c*B)*(B*p-a) := by
  by_cases hD : D = 0
  · subst D
    simp
    field_simp
    ring
  field_simp
  ring

theorem restore (x y u v t : ℝ) :
    (x-u+t) - (y-v+t) = (x-y) - (u-v) := by ring

#print axioms twoEnds
#print axioms balanced
#print axioms divisible
#print axioms blocked
#print axioms localAvg
#print axioms telescoping
#print axioms label
#print axioms restore
end BOC.HeightTri
