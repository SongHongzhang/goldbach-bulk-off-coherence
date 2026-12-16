import Mathlib

namespace BOC.BitOrbit

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem invert (E : Matrix ι ι ℤ) (h : E * E = 0) :
    (1 + E) * (1 - E) = 1 ∧ (1 - E) * (1 + E) = 1 := by
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_one, one_mul, h]
  constructor <;> abel

omit [DecidableEq ι] in
theorem disjoint (E : Matrix ι ι ℤ) (p : ι → Prop)
    (h : ∀ i j, E i j ≠ 0 → p i ∧ ¬ p j) : E * E = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases g : E i k = 0
  · rw [g, zero_mul]
  have e : E k j = 0 := by
    by_contra m
    exact (h i k g).2 (h k j m).1
  rw [e, mul_zero]

theorem fixed (E : Matrix ι ι ℤ) (X : Matrix ι κ ℤ)
    (h : ∀ i j, E i j ≠ 0 → ∀ k, X j k = 0) :
    (1 + E) * X = X := by
  rw [Matrix.add_mul, Matrix.one_mul]
  suffices E * X = 0 by rw [this, add_zero]
  ext i k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases c : E i j = 0
  · rw [c, zero_mul]
  rw [h i j c k, mul_zero]

theorem response [Fintype κ] (E : Matrix ι ι ℝ) (X Y : Matrix ι κ ℝ)
    (h : (1+E)*X = X) :
    (∑ i, ∑ j, ((1+E)*X : Matrix ι κ ℝ) i j * ((1+E)*Y : Matrix ι κ ℝ) i j) =
      (∑ i, ∑ j, X i j * Y i j) + ∑ i, ∑ j, X i j * (E*Y : Matrix ι κ ℝ) i j := by
  rw [h, Matrix.add_mul, Matrix.one_mul]
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem gain (s : Finset ι) (w : ι → ℝ)
    (h : ∀ i ∈ s, (1:ℝ)/2 ≤ w i) : (s.card : ℝ)/2 ≤ ∑ i ∈ s, w i := by
  have k := Finset.sum_le_sum h
  simpa [div_eq_mul_inv] using k

theorem flip {a b c : ℝ} (h : |a| < b-c) : a-b < -c ∧ c < a+b := by
  obtain ⟨l,r⟩ := abs_lt.mp h
  constructor <;> linarith

theorem survive {a b c d : ℕ} (h : a ≤ b) (k : a ≤ c) :
    (a-d) ≤ min (b-d) (c-d) := by omega

#print axioms invert
#print axioms disjoint
#print axioms fixed
#print axioms response
#print axioms gain
#print axioms flip
#print axioms survive
end BOC.BitOrbit
