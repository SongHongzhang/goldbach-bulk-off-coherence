import Mathlib

namespace BOC.HeightKokako
open Finset

theorem classSum (r l v W k : ℤ) (h : r+l = v + W*k) (a : ℤ) :
    a*r + a*l - a*v = W*(a*k) := by
  rw [← mul_add,h]; ring

theorem pullBack (a q W j : ℤ) (x : ℝ) :
    (q:ℝ)*x - ((W:ℝ)*a - j*q) =
      W*((q:ℝ)*((x+j)/W)-a) ∨ W = 0 := by
  by_cases h : W = 0
  · exact Or.inr h
  left
  have hw : (W:ℝ) ≠ 0 := by exact_mod_cast h
  field_simp
  ring

theorem congruence (a W r c : ℤ) (f : ℤ → ℂ)
    (h : ∀ j : ℤ, f (j+W) = f j) (hc : r = c + W*a) : f r = f c := by
  subst r
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih => rw [mul_add, mul_one, ← add_assoc, h, ih]
  | pred i ih =>
    rw [← h (c + W * _), mul_sub, mul_one, add_assoc, sub_add_cancel, ih]

theorem scalar (x : ℂ) (z : ℂ) (h : ‖z‖ = 1) : ‖z*x‖ = ‖x‖ := by
  simp [h]

theorem commonNorm {I : Type} (s : Finset I) (a : I → ℂ)
    (z : ℂ) (h : ‖z‖ = 1) :
    ‖∑ i ∈ s, z*a i‖ = ‖∑ i ∈ s, a i‖ := by
  rw [← Finset.mul_sum,scalar _ _ h]

theorem hits (p : ℝ) (b : ℝ) (hp : 1 < p) :
    1+(p*b-1)/(p-1)^2 = p/(p-1)^2*(p-2+b) := by
  have : 0 < p-1 := by linarith
  field_simp
  ring

theorem density (x y W P K : ℝ) (hp : 0 < P) (hk : 0 < K)
    (h : y = x*(W/P^2*K)) :
    W/P^2*x = y/K := by
  rw [h]
  field_simp

theorem completePeriod (N q : ℕ) (h : q ≤ N) :
    (N/q+1)*q ≤ 2*N := by
  have := Nat.div_mul_le_self N q
  rw [add_mul,one_mul]
  omega

#print axioms classSum
#print axioms pullBack
#print axioms congruence
#print axioms scalar
#print axioms commonNorm
#print axioms hits
#print axioms density
#print axioms completePeriod

end BOC.HeightKokako
