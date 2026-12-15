import Mathlib

namespace BOC.AffineCost

open Finset Polynomial Lagrange

variable {K ι : Type*} [NormedField K] [DecidableEq ι]

theorem ultraSum (U : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (s : Finset ι)
    (f : ι → K) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (U _ _).trans (max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj]))))

theorem weightedBound (U : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset ι) (x : ι → K) (y : K) (i : ι) (hi : i ∈ s)
    (hx : Set.InjOn x s) (hy : ∀ j ∈ s, y ≠ x j)
    (hd : ∀ j ∈ s, j ≠ i → ‖y-x j‖ = ‖x i-x j‖)
    (hs : ∀ j ∈ s, ‖y-x i‖ ≤ ‖y-x j‖)
    (f : K[X]) (hf : f.degree < s.card) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ j ∈ s, ‖nodalWeight s x j‖ * ‖f.eval (x j)‖ ≤
        ‖nodalWeight s x i‖ * a) :
    ‖f.eval y‖ ≤ a := by
  have he : f.eval y = (nodal s x).eval y *
      ∑ j ∈ s, nodalWeight s x j * (y-x j)⁻¹ * f.eval (x j) := by
    exact (congrArg (eval y) (eq_interpolate hx hf)).trans
      (eval_interpolate_not_at_node _ hy)
  have hn : ‖(nodal s x).eval y‖ * ‖nodalWeight s x i‖ = ‖y-x i‖ := by
    rw [eval_nodal, ← mul_prod_erase _ _ hi, norm_mul, mul_assoc, nodalWeight,
      prod_inv_distrib, norm_inv, norm_prod, norm_prod]
    have eq : ∏ j ∈ s.erase i, ‖y-x j‖ = ∏ j ∈ s.erase i, ‖x i-x j‖ :=
      prod_congr rfl fun j hj => hd j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    rw [eq, mul_inv_cancel₀, mul_one]
    rw [← norm_prod]
    exact norm_ne_zero_iff.mpr (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (mt (hx.eq_iff hi (mem_erase.mp hj).2).mp (mem_erase.mp hj).1.symm))
  rw [he, mul_sum]
  apply ultraSum U _ _ _ ha
  intro j hj
  have pos : 0 < ‖y-x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy j hj))
  simp only [norm_mul, norm_inv]
  rw [show ∀ a b c d : ℝ, a * (b * c⁻¹ * d) = a * (b*d) / c by
    intros; rw [div_eq_mul_inv]; ring, div_le_iff₀ pos]
  calc
    _ ≤ ‖(nodal s x).eval y‖ * (‖nodalWeight s x i‖ * a) :=
      mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg _)
    _ = ‖y-x i‖ * a := by rw [← mul_assoc, hn]
    _ ≤ _ := by rw [mul_comm a]; exact mul_le_mul_of_nonneg_right (hs j hj) ha

theorem capacity (U : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset ι) (x y : ι → K) (hx : Set.InjOn x s)
    (hy : ∀ i ∈ s, ∀ j ∈ s, y i ≠ x j)
    (hd : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ‖y i-x j‖ = ‖x i-x j‖)
    (hs : ∀ i ∈ s, ∀ j ∈ s, ‖y i-x i‖ ≤ ‖y i-x j‖)
    (d : ℕ) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hit : ∀ i ∈ s, ∃ f : K[X], f.degree ≤ d ∧
       (∀ j ∈ s, ‖f.eval (x j)‖ ≤ a j) ∧ a i < ‖f.eval (y i)‖) :
    s.card ≤ d := by
  by_contra! h
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => ‖nodalWeight s x j‖ * a j)
    (Finset.card_pos.mp (by omega))
  obtain ⟨f, hf, hb, hlt⟩ := hit i hi
  have hdeg : f.degree < s.card := lt_of_le_of_lt hf (by exact_mod_cast h)
  apply hlt.not_ge
  apply weightedBound U s x (y i) i hi hx (hy i hi) (hd i hi) (hs i hi) f hdeg (a i) (ha i hi)
  intro j hj
  exact (mul_le_mul_of_nonneg_left (hb j hj) (norm_nonneg _)).trans (hmax j hj)

theorem triangular (d : ℕ) : 2 * ∑ i ∈ range d, (i+1) = d*(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add 2, ih]
    ring

end BOC.AffineCost
#print axioms BOC.AffineCost.ultraSum
#print axioms BOC.AffineCost.weightedBound
#print axioms BOC.AffineCost.capacity
#print axioms BOC.AffineCost.triangular
