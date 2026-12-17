import Mathlib

namespace BOC.HeightWrybill

open Finset

theorem degree {ι : Type} [Fintype ι] (x : ι → ℤ) (σ : Equiv.Perm ι) (n : ℤ) :
    2 * (∑ i, (x i * (n - x (σ i)) - x i * (n - x i))) =
    ∑ i, (x i - x (σ i))^2 := by
  have h : ∑ i, (x i ^ 2 - x (σ i) ^ 2) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp σ (fun i => x i ^ 2), sub_self]
  conv_rhs => rw [← add_zero (∑ i, (x i - x (σ i))^2), ← h]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem budget (a e l d n u : ℤ) :
    (a + 4*l*(d-(n-1)) + e) - d*(4*l+8*u) =
    a - 4*l*(n-1) - 8*d*u + e := by ring

theorem differences (p r : ℤ) (h : |p| ≤ 2) (g : |r| ≤ 2) (o : p*r ≤ 0) :
    |p+r| ≤ 2 := by
  rw [abs_le] at *
  by_cases hp : 0 < p
  · have : r ≤ 0 := by nlinarith
    omega
  by_cases hn : p < 0
  · have : 0 ≤ r := by nlinarith
    omega
  omega

theorem penalty (b w a d e : ℤ) (hb : 0 < b)
    (hd : 4 ≤ d) (ha : a < 2*b) (he : e = min 0 (b-w)) :
    2*e < b*d - 2*a := by
  have : e ≤ 0 := he ▸ min_le_left _ _
  nlinarith

theorem tie (m k : ℤ) (h : k ≤ m) :
    min 0 (2*m-1-2*k) = if k=m then -1 else 0 := by
  split <;> omega

theorem blocks : (2*2-1 : ℤ) = 3 ∧ 1-2 = (-1 : ℤ) ∧ 1-4+3 = (0 : ℤ) := by decide

theorem carry (a b : ℕ) :
    ¬ 5 ∣ (2:ℕ)^a * 3^b := by
  have p : Nat.Prime 5 := by decide
  exact fun h => (p.dvd_mul.mp h).elim
    (fun u => (by decide : ¬ 5 ∣ (2:ℕ)) (p.dvd_of_dvd_pow u))
    (fun u => (by decide : ¬ 5 ∣ (3:ℕ)) (p.dvd_of_dvd_pow u))

#print axioms degree
#print axioms budget
#print axioms differences
#print axioms penalty
#print axioms tie
#print axioms blocks
#print axioms carry

end BOC.HeightWrybill
