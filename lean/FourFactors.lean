import Mathlib

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

namespace BOC.FourFactors

theorem reverseProduct {n : ℕ} (hn : Squarefree n) (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) :
    (∑ d ∈ n.divisors, (μ (n/d) : ℝ) * f d) =
      (μ n : ℝ) * ∏ p ∈ n.primeFactors, (1 - f p) := by
  rw [hf.prodPrimeFactors_one_sub f hn.ne_zero, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have had := (Nat.mem_divisors.mp hd).1
  have hs : Squarefree (d*(n/d)) := by rw [Nat.mul_div_cancel' had]; exact hn
  obtain ⟨hc,hsd,_⟩ := Nat.squarefree_mul_iff.mp hs
  have e : μ n * μ d = μ (n/d) := by
    have he := isMultiplicative_moebius.map_mul_of_coprime hc
    rw [Nat.mul_div_cancel' had] at he
    rw [he, mul_right_comm, ← sq, moebius_sq_eq_one_of_squarefree hsd, one_mul]
  rw [← mul_assoc, ← Int.cast_mul, e]

theorem marks {α p q x y u v δ : ℝ} (hp : α ≤ p) (hq : α ≤ q)
    (hx : 1 - δ ≤ x) (hy : 1 - δ ≤ y)
    (hl : p + u = x) (hr : q + v = y) (h : u < α ∨ v < α) :
    1 - δ < p + q := by
  rcases h with h|h <;> linarith

/-- Bound a weighted combination of rectangular tests by the two coefficient masses. -/
theorem rectangle {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (f : ι → κ → ℝ)
    {M E : ℝ} (hM : 0 ≤ M)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j)
    (h1 : ∑ i ∈ I, a i ≤ E) (h2 : ∑ j ∈ J, b j ≤ E)
    (h : ∀ i ∈ I, ∀ j ∈ J, |f i j| ≤ M) :
    |∑ i ∈ I, ∑ j ∈ J, a i*b j*f i j| ≤ E^2*M := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, a i*b j*M := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j hj => ?_
      have hp := mul_nonneg (ha i hi) (hb j hj)
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (h i hi j hj) hp
    _ = (∑ i ∈ I, a i) * (∑ j ∈ J, b j) * M := by
      simp_rw [← sum_mul, ← mul_sum, ← sum_mul]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (sum_nonneg hb) ((sum_nonneg ha).trans h1)) hM

theorem cutoff : (37:ℝ)/38 + 2/100 < 497/500 ∧
    (497:ℝ)/500 < 199/200 ∧ (199:ℝ)/200 < 1-1/2^25 := by norm_num

theorem gain (L : ℝ) (h : 0 < L) :
    6*L < (1-199/200-2/(1024*(1-1/1024^2)^2)) * (8192*L) / π := by
  rw [lt_div_iff₀ pi_pos]
  have hp := mul_lt_mul_of_pos_left pi_lt_four h
  linarith

end BOC.FourFactors

#print axioms BOC.FourFactors.reverseProduct
#print axioms BOC.FourFactors.marks
#print axioms BOC.FourFactors.rectangle
#print axioms BOC.FourFactors.cutoff
#print axioms BOC.FourFactors.gain
