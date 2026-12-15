import Mathlib

namespace BOC.ShortRank
open Finset

theorem bit {k : ℕ} (hk : 0 < k) :
    (2 : ZMod 2)^(k-1) = if k = 1 then 1 else 0 := by
  by_cases h : k = 1
  · simp [h]
  rw [ite_eq_right h, show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : k-1 ≠ 0)]

theorem power {m : ℕ} (hm : 0 < m.primeFactors.card) :
    (2 : ZMod 2)^(m.primeFactors.card-1) = 1 ↔ IsPrimePow m := by
  rw [bit hm, isPrimePow_iff_card_primeFactors_eq_one]
  split <;> simp_all

theorem endpoint (x d e : ℕ) (he : 0 < e) :
    (d*e)^2 ≤ x ∧ d*e^2 ∣ x ↔ d^2 ≤ x / e^2 ∧ e^2 ∣ x ∧ d ∣ x / e^2 := by
  rw [mul_pow, Nat.le_div_iff_mul_le (by positivity : 0 < e^2)]
  constructor
  · rintro ⟨h, a, ha⟩
    refine ⟨h, ⟨d*a, by rw [ha]; ring⟩, ?_⟩
    rw [ha, show d*e^2*a = d*a*e^2 by ring, Nat.mul_div_cancel _ (by positivity : 0 < e^2)]
    exact dvd_mul_right _ _
  · rintro ⟨h, h1, a, ha⟩
    refine ⟨h, a, ?_⟩
    calc
      _ = x / e^2 * e^2 := (Nat.div_mul_cancel h1).symm
      _ = _ := by rw [ha]; ring

theorem modulus {d e X Y : ℕ} (hd : (d*e)^2 ≤ X^2) (he : e ≤ Y) :
    d*e^2 ≤ X*Y := by
  have h : d*e ≤ X := by nlinarith
  rw [pow_two, ← mul_assoc]
  exact Nat.mul_le_mul h he

theorem rankBit {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) :
    (Matrix.diagonal a).rank = Fintype.card {i // a i ≠ 0} :=
  Matrix.rank_diagonal a

theorem flip (a : ZMod 2) : (1+a ≠ 0) ↔ a = 0 := by
  have h : a = 0 ∨ a = 1 := by exact (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a
  rcases h with rfl | rfl <;> simp [show (1:ZMod 2)+1=0 by decide]

theorem price (a b u : ℝ) :
    (u+(1-u)*a)+(u+(1-u)*(1-b))=1+u+(1-u)*(a-b) := by ring

theorem compare {u m x y t : ℝ} (hu : u < 1) :
    (1+u)*m+(1-u)*t ≤ (1+u)*m+(1-u)*(x-y) ↔ t ≤ x-y := by
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ (by linarith : 0 < 1-u)]

theorem symmetric (a b u : ℝ) :
    (2*u+(1-u)^2*a)+(2*u+(1-u)^2*(1-b))=(1+u)^2+(1-u)^2*(a-b) := by ring

end BOC.ShortRank
#print axioms BOC.ShortRank.bit
#print axioms BOC.ShortRank.power
#print axioms BOC.ShortRank.endpoint
#print axioms BOC.ShortRank.modulus
#print axioms BOC.ShortRank.rankBit
#print axioms BOC.ShortRank.flip
#print axioms BOC.ShortRank.price
#print axioms BOC.ShortRank.compare
#print axioms BOC.ShortRank.symmetric
