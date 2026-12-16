import Mathlib

namespace BOC.HeightLily

open Finset

theorem contents {ι κ : Type} (s : Finset ι) (t : Finset κ) (f : ι → ℕ) (g : κ → ℕ) :
    (s ×ˢ t).gcd (fun z => f z.1 * g z.2) = s.gcd f * t.gcd g := by
  apply Nat.dvd_antisymm
  · have h (i) (hi : i ∈ s) :
        (s ×ˢ t).gcd (fun z => f z.1 * g z.2) ∣ t.gcd (fun j => f i * g j) :=
      Finset.dvd_gcd fun j hj => Finset.gcd_dvd (mem_product.mpr ⟨hi, hj⟩ : (i,j) ∈ s ×ˢ t)
    have e : (s.gcd fun i => f i * t.gcd g) = s.gcd f * t.gcd g := by
      rw [Finset.gcd_mul_right]; simp
    rw [← e]
    apply Finset.dvd_gcd
    intro i hi
    simpa only [Finset.gcd_mul_left, normalize_eq] using h i hi
  · apply Finset.dvd_gcd
    intro z hz
    exact mul_dvd_mul (Finset.gcd_dvd (mem_product.mp hz).1) (Finset.gcd_dvd (mem_product.mp hz).2)

theorem starts (m c l : ℕ) (hc : c ≤ 1) (hl : l < m) :
    (if c = 1 then 1 else if 0 < m-c-l then 2 else 3) = 2-c ∧
    c + 2*(m-c-l) + 3*l = 2*m-c+l := by
  split_ifs <;> omega

theorem exponent (m c l N : ℤ) :
    2*(N-1)+2*m - ((N-1)*(2-c)+(2*m-c+l)) = N*c-l := by ring

theorem cutoff (k a : ℝ) :
    0 ≤ k-min k a ∧ 4*a*(k-min k a) ≤ k^2 := by
  constructor
  · exact sub_nonneg.mpr (min_le_left _ _)
  · rcases le_total k a with h|h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith [sq_nonneg (k-2*a)]

theorem excess (m N : ℤ) :
    3*((m+1)*(N-1)+2*m) - (2*(N-1)+2*m) = (3*m+1)*(N-1)+4*m := by ring

theorem twice (A x D : ℤ) :
    6*(2*A*(4*x^2-D))^2 + 3*(8*A*x)^2*(D-x^2) - 2*12*A^2*D^2 =
      192*A^2*x^4 := by ring

theorem mixed (A u x D : ℤ) :
    4*(2*A*(4*x^2-D))*(4*u*x) + (8*A*x)*(4*u)*(D-x^2) =
      96*A*u*x^3 := by ring

theorem orientation (J W M T e : ℝ) (h : J = W - M - T + e)
    (hW : W ≥ M-1/2304) (ht : T ≤ 1/2^21) (he : |e| ≤ 1/4608) :
    -1/1152 ≤ J := by
  linarith [(abs_le.mp he).1]

#print axioms contents
#print axioms starts
#print axioms exponent
#print axioms cutoff
#print axioms excess
#print axioms twice
#print axioms mixed
#print axioms orientation

end BOC.HeightLily
