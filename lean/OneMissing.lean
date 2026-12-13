import Mathlib

open Finset Real

namespace BOC.OneMissing

/-- Charge an integer once for every bad prime that it contains. -/
theorem sieve {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (bad : ι → κ → Prop) [DecidableRel' : ∀ i j, Decidable (bad i j)]
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) - (∑ j ∈ t, ∑ i ∈ s with bad i j, w i) ≤
      ∑ i ∈ s with ∀ j ∈ t, ¬ bad i j, w i := by
  classical
  simp only [sum_filter]
  rw [sum_comm (s := t), ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hn : ∀ j ∈ t, 0 ≤ if bad i j then w i else 0 := fun j _ => by
    split <;> simp [hw i hi]
  split
  · exact sub_le_self _ (sum_nonneg hn)
  · rename_i h
    push Not at h
    obtain ⟨j, hj, hb⟩ := h
    have hk := single_le_sum hn hj
    simp only [hb, ↓reduceIte] at hk
    exact sub_nonpos.mpr hk

theorem mertensFactor {g : ℝ} (hg : g ≤ 0.5773) : 0.5614 < exp (-g) := by
  rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
  refine (exp_le_exp.mpr hg).trans_lt ?_
  refine (exp_bound' (by norm_num : (0:ℝ) ≤ 0.5773) (by norm_num)
    (by decide : 0 < 8)).trans_lt ?_
  norm_num [sum_range_succ, Nat.factorial]

/-- The cutoff exponent 81/40 suffices at p=13. -/
theorem thirteen {g : ℝ} (hg : g ≤ 0.5773) :
    1 - exp (-(2 * (1/200))) / 11 <
      exp (-g) * (2*(81/40) - 1 - (81/40) * log (81/40)) := by
  have hl : log (81/40) < 0.7056 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have h := (abs_sub_le_iff.mp (exp_bound
      (by norm_num : |(0.7056:ℝ)| ≤ 1) (by decide : 0 < 8))).2
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  have hb : (1.62115:ℝ) < 2*(81/40) - 1 - (81/40) * log (81/40) := by linarith
  have h := mul_lt_mul_of_pos_right (mertensFactor hg) (by norm_num : (0:ℝ) < 1.62115)
  exact lt_trans (by linarith [add_one_le_exp (-(2*(1/200)):ℝ)])
    (h.trans (mul_lt_mul_of_pos_left hb (exp_pos _)))

/-- The optimized one-step sieve works through p=29. -/
theorem through29 {g : ℝ} (hg : g ≤ 0.5773) :
    1 - exp (-(2 * (1/100))) / 27 < exp (-g) * (exp 1 - 1) := by
  have h := mul_lt_mul_of_pos_right (mertensFactor hg) (by norm_num : (0:ℝ) < 1.71828)
  have hb : 1.71828 < exp 1 - 1 := by linarith [exp_one_gt_d9]
  exact lt_trans (by linarith [add_one_le_exp (-(2*(1/100)):ℝ)])
    (h.trans (mul_lt_mul_of_pos_left hb (exp_pos _)))

end BOC.OneMissing

#print axioms BOC.OneMissing.sieve
#print axioms BOC.OneMissing.mertensFactor
#print axioms BOC.OneMissing.thirteen
#print axioms BOC.OneMissing.through29
