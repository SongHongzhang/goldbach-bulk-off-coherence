import Mathlib

open MeasureTheory Finset
noncomputable section
namespace BOC.Exterior

/-- Bessel on a finite set of integer frequencies, with the unit interval convention. -/
theorem bessel (s : Finset ℤ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 1))) :
    ∑ j ∈ s, ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) f j‖ ^ 2 ≤
      ∫ x in (0:ℝ)..1, ‖f x‖ ^ 2 := by
  have h := hasSum_sq_fourierCoeffOn (show (0:ℝ) < 1 by norm_num) hf
  simpa using (h.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

/-- Two possible multipliers suffice throughout a dyadic block.
The choice is allowed to depend on the frequency. -/
theorem two (s : Finset ℤ) (f : Bool → ℝ → ℂ) (b : ℤ → Bool)
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict (Set.Ioc 0 1)))
    {B : ℝ} (hB : ∀ i, (∫ x in (0:ℝ)..1, ‖f i x‖ ^ 2) ≤ B) :
    ∑ j ∈ s, ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (f (b j)) j‖ ^ 2 ≤ 2*B := by
  let c := fun i j => ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (f i) j‖ ^ 2
  calc
    _ ≤ ∑ j ∈ s, (c true j + c false j) := by
      refine sum_le_sum fun j _ => ?_
      change c (b j) j ≤ _
      cases b j
      · exact le_add_of_nonneg_left (sq_nonneg _)
      · exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add ((bessel s _ (hf true)).trans (hB true))
        ((bessel s _ (hf false)).trans (hB false))

theorem count (s : Finset ℤ) (u : ℤ → ℂ) {B t : ℝ} (ht : 0 < t)
    (hu : ∀ j ∈ s, t ≤ ‖u j‖) (hs : ∑ j ∈ s, ‖u j‖ ^ 2 ≤ B) :
    (s.card : ℝ) ≤ B / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  have h := sum_le_sum (s := s) (fun j hj => pow_le_pow_left₀ ht.le (hu j hj) 2)
  simpa using h.trans hs

theorem budget (n H Q : ℝ) (hn : 0 < n) (hH : 0 < H) (hQ : 0 < Q) :
    2*(4*(n^2*H^5/Q)*(n*H)) / (n/H)^2 = 8*n*H^8/Q := by
  field_simp
  ring

/-- The order split for a sparse subset of the shifts. -/
theorem sparse {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) {δ R : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, a i ≤ δ)
    (hr : ∀ i ∈ s, a i ≤ (r i)⁻¹) :
    ∑ i ∈ s, w i * a i ≤
      (∑ i ∈ s with r i ≤ R, w i) * δ + ∑ i ∈ s with ¬ r i ≤ R, w i / r i := by
  rw [← sum_filter_add_sum_filter_not s (fun i => r i ≤ R) (fun i => w i * a i),
    sum_mul]
  refine add_le_add (sum_le_sum fun i hi => ?_) (sum_le_sum fun i hi => ?_)
  · exact mul_le_mul_of_nonneg_left (ha i (mem_filter.mp hi).1) (hw i (mem_filter.mp hi).1)
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hr i (mem_filter.mp hi).1) (hw i (mem_filter.mp hi).1)

end BOC.Exterior

#print axioms BOC.Exterior.bessel
#print axioms BOC.Exterior.two
#print axioms BOC.Exterior.count
#print axioms BOC.Exterior.budget
#print axioms BOC.Exterior.sparse
