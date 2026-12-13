import Mathlib

open Finset

namespace BOC.LayersBV

/-- The uniform estimate permits a separate sign for each cofactor. -/
theorem dual {ι : Type*} (s : Finset ι) (a : ι → ℝ) (B : ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, |w i| ≤ 1) → |∑ i ∈ s, w i * a i| ≤ B) :
    ∑ i ∈ s, |a i| ≤ B := by
  let w : ι → ℝ := fun i => if 0 ≤ a i then 1 else -1
  have e (i : ι) : w i * a i = |a i| := by
    dsimp [w]
    split
    · rename_i hi
      rw [one_mul, abs_of_nonneg hi]
    · rename_i hi
      rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
  have hw (i : ι) : |w i| ≤ 1 := by simp [w, apply_ite abs]
  simpa only [e, abs_of_nonneg (sum_nonneg (s := s) (f := fun i => |a i|)
    (fun i _ => abs_nonneg (a i)))] using h w hw

/-- Complementary summands turn a truncated square into an even projection. -/
theorem reflectSq {ι : Type*} [Fintype ι] (r : Equiv.Perm ι) (w t : ι → ℝ) (s : ℝ)
    (hw : ∀ i, w (r i) = s * w i) (ht : ∀ i, t (r i) = -t i) :
    ∑ i, w i * t i ^ 2 = (1 + s) * ∑ i, w i * (max (t i) 0) ^ 2 := by
  have h : ∑ i, w i * (max (-t i) 0) ^ 2 = s * ∑ i, w i * (max (t i) 0) ^ 2 := by
    rw [← Equiv.sum_comp r (fun i => w i * (max (-t i) 0) ^ 2), mul_sum]
    exact sum_congr rfl fun i _ => by simp only [hw, ht, neg_neg, mul_assoc]
  rw [add_mul, one_mul, ← h, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (t i) with hi | hi
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    ring
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
    ring

/-- Three differences kill a quadratic, even with a translated origin. -/
theorem third (x a b c : ℝ) :
    x^2 - (x-a)^2 - (x-b)^2 - (x-c)^2 + (x-a-b)^2 +
      (x-a-c)^2 + (x-b-c)^2 - (x-a-b-c)^2 = 0 := by ring

/-- The composite-only test on the two-prime layer. -/
theorem pair {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (a+b)^2 - (b-a)^2 - (a+b) * ((a+b) - (b-a)) =
      2*a*(b-a) ∧ 0 < 2*a*(b-a) := by
  exact ⟨by ring, mul_pos (mul_pos (by norm_num) ha) (sub_pos.mpr hab)⟩

end BOC.LayersBV

#print axioms BOC.LayersBV.dual
#print axioms BOC.LayersBV.reflectSq
#print axioms BOC.LayersBV.third
#print axioms BOC.LayersBV.pair
