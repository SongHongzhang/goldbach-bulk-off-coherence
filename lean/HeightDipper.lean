import Mathlib

namespace BOC.HeightDipper

open Finset

theorem crossEdge (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    a*d+b*c-(a*d*(1-b)*(1-c)+b*c*(1-a)*(1-d)) ≤
      a*d*(b+c)+b*c*(a+d) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> decide

theorem matched (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    a*(1-b)+b*(1-a)+2*a*b = a+b := by
  interval_cases a <;> interval_cases b <;> decide

theorem size (c k N : ℕ) (hc : c ≤ 1) (_hk : k ≤ N) :
    N*c + (N-k) ≤ 2*N := by
  have := Nat.mul_le_mul_left N hc
  simp at this
  omega

theorem digit (m i b : ℕ) (hi : i < m) (hb : b ≤ 1) :
    (2:ℚ)^m * ((2:ℚ)^(m-i-b))⁻¹ = (2:ℚ)^i * (1+b) := by
  rw [← div_eq_mul_inv, div_eq_iff (by positivity)]
  interval_cases b
  · norm_num
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  · norm_num
    rw [← pow_succ, ← pow_add]
    congr 1
    omega

theorem binarySum (m : ℕ) (b : ℕ → ℚ) :
    ∑ i ∈ range m, (2:ℚ)^i * (1+b i) =
      (2:ℚ)^m-1+∑ i ∈ range m, (2:ℚ)^i*b i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, sum_range_succ, pow_succ]; ring

theorem offPair (p q : ℤ) (u : ℕ) (h : ¬ (2:ℤ)^u ∣ p-q)
    (w : ℤ) : ¬ (2:ℤ)^u ∣ p-q+2^u*w := by
  rwa [dvd_add_left (dvd_mul_right _ _)]

theorem localSum {ι : Type*} [Fintype ι] (b c k : ι → ℚ) (N m : ℚ)
    (h : ∀ i, m*b i=m-1+N+N*c i-k i) :
    m * ∑ i, b i - Fintype.card ι * (m-1+N) =
      N * ∑ i, c i - ∑ i, k i := by
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    card_univ, nsmul_eq_mul]
  ring

theorem recover (M d N c k l : ℚ) (h : M*l=d*(M-1+N)+N*c-k) :
    M*l-d*(M-1+N)=N*c-k := by linarith

#print axioms crossEdge
#print axioms matched
#print axioms size
#print axioms digit
#print axioms binarySum
#print axioms offPair
#print axioms localSum
#print axioms recover

end BOC.HeightDipper
