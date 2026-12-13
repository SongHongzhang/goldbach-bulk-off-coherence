import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace BOC.TwoMarks

theorem invert (g : ArithmeticFunction ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, (μ (n/d) : ℝ) * (∑ k ∈ d.divisors, g k)) = g n := by
  have hc : (μ : ArithmeticFunction ℝ) * (ζ * g) = g := by
    rw [← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]
  have e := congrArg (fun f : ArithmeticFunction ℝ => f n) hc
  change ((μ : ArithmeticFunction ℝ) * (ζ * g)) n = g n at e
  rw [ArithmeticFunction.mul_apply] at e
  simp only [intCoe_apply, coe_zeta_mul_apply] at e
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℝ) * (∑ k ∈ b.divisors, g k))] at e
  exact e

theorem tail (n Y : ℕ) :
    log n - (∑ k ∈ n.divisors with k ≤ Y, Λ k) =
    ∑ k ∈ n.divisors with Y < k, Λ k := by
  rw [log_apply, ← vonMangoldt_sum]
  have h := sum_filter_add_sum_filter_not n.divisors (fun k => k ≤ Y) (fun k => Λ k)
  simp only [not_le] at h
  exact sub_eq_of_eq_add' h.symm

/-- Pick a factor of a divisor first. The remaining divisor runs over the quotient. -/
theorem extract {n : ℕ} (hn : n ≠ 0) (g : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ n.divisors, (∑ k ∈ d.divisors, g k) * F d (n/d)) =
    ∑ k ∈ n.divisors, g k * ∑ u ∈ (n/k).divisors, F (k*u) (n/k/u) := by
  have step (d : ℕ) (hd : d ∈ n.divisors) :
      (∑ k ∈ d.divisors, g k) * F d (n/d) =
      ∑ k ∈ n.divisors, if k ∣ d then g k * F d (n/d) else 0 := by
    rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hn (Nat.mem_divisors.mp hd).1, sum_mul]
  rw [sum_congr rfl step, sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hkp := Nat.pos_of_mem_divisors hk
  obtain ⟨b,rfl⟩ := (Nat.mem_divisors.mp hk).1
  have hb : b ≠ 0 := right_ne_zero_of_mul hn
  rw [← sum_filter, mul_sum, Nat.mul_div_cancel_left _ hkp]
  symm
  refine sum_nbij' (fun u => k*u) (fun d => d/k) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left k (Nat.mem_divisors.mp hu).1, hn⟩, dvd_mul_right _ _⟩
  · intro d hd
    obtain ⟨hd', ⟨u,rfl⟩⟩ := mem_filter.mp hd
    rw [Nat.mul_div_cancel_left _ hkp]
    exact Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left hkp (Nat.mem_divisors.mp hd').1, hb⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hkp
  · exact fun _ hd => Nat.mul_div_cancel' (mem_filter.mp hd).2
  · intro u _
    rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hkp]

theorem budget {k α β ε a b c : ℝ} (he : 0 < ε) (hc : c ≤ ε)
    (ha : 1/2 - ε < a) (hb : 1/2 - ε < b) (h : a+b ≤ 2-k+α+β) :
    a+b+c ≤ 2-(k-α-β-2*ε) ∧
    max (a+c) b ≤ 3/2-(k-α-β-2*ε) := by
  constructor
  · linarith
  · exact max_le (by linarith) (by linarith)

end BOC.TwoMarks

#print axioms BOC.TwoMarks.invert
#print axioms BOC.TwoMarks.tail
#print axioms BOC.TwoMarks.extract
#print axioms BOC.TwoMarks.budget
