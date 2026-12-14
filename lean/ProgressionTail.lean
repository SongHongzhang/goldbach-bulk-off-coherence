import Mathlib

open Finset Real
noncomputable section
namespace BOC.ProgressionTail

/-- Bound an elementary symmetric sum by evaluating a generating function at x. -/
theorem tilt {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ℕ)
    {x : ℝ} (hx : 0 < x) (hw : ∀ i, 0 ≤ w i) :
    (∑ t ∈ s.powersetCard a, ∏ i ∈ t, w i) ≤ exp (x * ∑ i ∈ s, w i) / x^a := by
  rw [le_div_iff₀ (pow_pos hx _), mul_comm, mul_sum]
  calc
    _ = ∑ t ∈ s.powersetCard a, ∏ i ∈ t, (x * w i) := by
      refine sum_congr rfl fun t ht => ?_
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2]
    _ ≤ ∑ t ∈ s.powerset, ∏ i ∈ t, (x * w i) := by
      refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => ?_
      · exact mem_powerset.mpr (mem_powersetCard.mp ht).1
      · exact prod_nonneg fun i _ => mul_nonneg hx.le (hw i)
    _ ≤ _ := by
      rw [← prod_one_add, mul_sum]
      exact Real.prod_one_add_le_exp_sum s fun i => mul_nonneg hx.le (hw i)

/-- A bound on the union, assuming the CRT estimate for each chosen divisor. -/
theorem cover {ι α : Type*} (s : Finset ι) (w : ι → ℝ) (a : ℕ)
    (bad : Finset α) (event : Finset ι → Finset α) {x B : ℝ} (hx : 0 < x)
    (hB : 0 ≤ B) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ j ∈ bad, ∃ t ∈ s.powersetCard a, j ∈ event t)
    (he : ∀ t ∈ s.powersetCard a, ((event t).card : ℝ) ≤ B * ∏ i ∈ t, w i) :
    (bad.card : ℝ) ≤ B * (exp (x * ∑ i ∈ s, w i) / x^a) := by
  classical
  have hu : bad ⊆ (s.powersetCard a).biUnion event :=
    fun j hj => mem_biUnion.mpr (hc j hj)
  have hb : bad.card ≤ ∑ t ∈ s.powersetCard a, (event t).card :=
    (card_le_card hu).trans card_biUnion_le
  calc
    _ ≤ ∑ t ∈ s.powersetCard a, ((event t).card : ℝ) := by exact_mod_cast hb
    _ ≤ ∑ t ∈ s.powersetCard a, B * ∏ i ∈ t, w i := sum_le_sum he
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tilt s w a hx hw) hB

/-- Transfer a one-sided bound through a positive multiplicative factor. -/
theorem transfer {p w u j e b C : ℝ} (hw : 0 < w) (hp : w*u - e ≤ p)
    (hj : |j-u| ≤ b) (h : p < -w*(C+b)-e) : j < -C := by
  have : u < -(C+b) := by
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith
  linarith [(abs_le.mp hj).2]

theorem necessary {p w u j e b C : ℝ} (hw : 0 < w) (hp : w*u - e ≤ p)
    (hj : |j-u| ≤ b) (h : -C ≤ j) : -w*(C+b)-e ≤ p := by
  by_contra! hn
  exact h.not_gt (transfer hw hp hj hn)

end BOC.ProgressionTail

#print axioms BOC.ProgressionTail.tilt
#print axioms BOC.ProgressionTail.cover
#print axioms BOC.ProgressionTail.transfer
#print axioms BOC.ProgressionTail.necessary
