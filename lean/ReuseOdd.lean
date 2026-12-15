import Mathlib

namespace BOC.ReuseOdd

open Finset

theorem dual {ι : Type*} (s : Finset ι) (a t : ι → ℝ) (M : ℝ)
    (ht : ∀ i, 0 ≤ t i)
    (h : ∀ b : ι → ℝ, (∀ i, |b i| ≤ t i) → |∑ i ∈ s, b i * a i| ≤ M) :
    ∑ i ∈ s, t i * |a i| ≤ M := by
  let b := fun i => if 0 ≤ a i then t i else -t i
  have hb : ∀ i, |b i| ≤ t i := by
    intro i
    dsimp [b]
    split <;> simp [abs_of_nonneg (ht i)]
  refine le_trans ?_ ((le_abs_self _).trans (h b hb))
  apply sum_le_sum
  intro i _
  dsimp [b]
  split
  · next hi => simp [abs_of_nonneg hi]
  · next hi => simp [abs_of_neg (lt_of_not_ge hi)]

theorem replaceOdd (cp co hi lo left right err : ℝ)
    (h : cp - co = err) (h' : co = hi + lo + (left + right)/2) :
    2*(cp-hi) = left + right + 2*(lo+err) := by linarith

theorem replacePositive (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℤ) - k + ((k - 1 : ℕ) : ℤ) = 0 := by omega

theorem whole (pp oo cp hi e r : ℝ)
    (h : pp = oo + 2*cp + e) (h' : 2*(cp-hi) = r) :
    pp - (oo+2*hi) = e+r := by linarith

theorem scalar (H o c t g : ℝ) :
    H^2*(o*t+2*c*g) = H*o*(H*t)+2*(H*c)*(H*g) := by ring

theorem disjoint (o c t g : ℤ) (h : o*c = 0) :
    |o*t+2*c*g| = |o*t|+2*|c*g| := by
  rcases mul_eq_zero.mp h with h | h
  · simp [h, mul_assoc, abs_mul]
  · simp [h]

theorem ranges : (0.50005 + 0.000002 : ℝ) < 0.5001 ∧
    (0.519 + 0.000002 : ℝ) < 0.52 ∧
    (1-1/10000+0.000002 : ℝ) < 1 := by norm_num

end BOC.ReuseOdd
#print axioms BOC.ReuseOdd.dual
#print axioms BOC.ReuseOdd.replaceOdd
#print axioms BOC.ReuseOdd.replacePositive
#print axioms BOC.ReuseOdd.whole
#print axioms BOC.ReuseOdd.scalar
#print axioms BOC.ReuseOdd.disjoint
#print axioms BOC.ReuseOdd.ranges
