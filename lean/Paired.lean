import Mathlib

open Finset

namespace BOC.Paired

/-- Multiplying a divisor of the fixed modulus by a coprime variable. -/
theorem modulus {b h k : ℕ} (hk : 0 < k) (hh : h ∣ k) (hb : b.Coprime k) :
    (b * h).gcd k = h ∧ (b * h).lcm k = b * k := by
  have e := Nat.gcd_mul_of_coprime_of_dvd hb hh
  refine ⟨e, ?_⟩
  have pos : 0 < h := Nat.pos_of_dvd_of_pos hh hk
  have eq := Nat.gcd_mul_lcm (b * h) k
  rw [e] at eq
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [eq]
  ring

/-- Möbius cancellation among all subsets of a nonempty set of primes. -/
theorem vanish {ι : Type*} (s : Finset ι) (h : s.Nonempty) (c : ℝ) :
    (∑ a ∈ s.powerset, (∏ _i ∈ a, (-1 : ℝ)) * c) = 0 := by
  rw [← sum_mul, ← prod_one_add]
  obtain ⟨i, hi⟩ := h
  rw [prod_eq_zero hi (by norm_num), zero_mul]

/-- Worst-case exponents in the sharp interval estimate. -/
theorem budget (d q : ℝ) (hd : d ≤ 5001/10000) (hq : q ≤ 52/100) :
    (d + q) * (1/2 + 7/20) + max d q / 4 + 1/2000 < 999/1000 ∧
    (d + q) * (1/2 + 3/8) + max d q / 8 + 1/2000 < 999/1000 := by
  have hm : max d q ≤ 52/100 := max_le (by linarith) hq
  constructor <;> linarith

/-- Identities before any error estimate. Here a,b,c represent PP, PE, EE. -/
theorem transfer (a b c s : ℝ) :
    c - a = ((a + 2*b + c) - 4*s) - 2*((a + b) - 2*s) ∧
    (a - 2*b + c) - 4*(a - s) =
      ((a + 2*b + c) - 4*s) - 4*((a + b) - 2*s) := by
  constructor <;> ring

end BOC.Paired

#print axioms BOC.Paired.modulus
#print axioms BOC.Paired.vanish
#print axioms BOC.Paired.budget
#print axioms BOC.Paired.transfer
