import Mathlib

open Real Set
noncomputable section
namespace BOC.PowerChoice

def bump (x : ℝ) := x * exp (-2*x)
def score (M D x : ℝ) := M * exp (-2*x) + 2*D * log x

theorem bump_deriv (x : ℝ) :
    HasDerivAt bump ((1-2*x)*exp (-2*x)) x := by
  have h := (hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_mul (-2)).exp)
  convert h using 1
  · rfl
  ring

theorem rising : StrictMonoOn bump (Iic (1/2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun x _ => (bump_deriv x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Iic, mem_Iio] at hx
  rw [(bump_deriv x).deriv]
  exact mul_pos (by linarith) (exp_pos _)

theorem falling : AntitoneOn bump (Ici (1/2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (bump_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (bump_deriv x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(bump_deriv x).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le

theorem score_deriv (M D : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (score M D) (2*(D-M*bump x)/x) x := by
  have h := ((((hasDerivAt_id' x).const_mul (-2)).exp).const_mul M).add
    ((Real.hasDerivAt_log hx.ne').const_mul (2*D))
  convert h using 1
  · rfl
  unfold bump
  field_simp
  ring

/-- Only the two endpoints and at most one point on the rising branch matter. -/
theorem candidates {M D a b : ℝ} (hM : 0 < M) (ha : 0 < a) (hab : a ≤ b) :
    ∃ x ∈ Icc a b, IsMaxOn (score M D) (Icc a b) x ∧
      (x = a ∨ x = b ∨ (x ≤ 1/2 ∧ M * bump x = D)) := by
  have hcont : ContinuousOn (score M D) (Icc a b) :=
    fun x hx => (score_deriv M D (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  by_cases hl : x = a
  · exact ⟨x,hx,hmax,Or.inl hl⟩
  by_cases hr : x = b
  · exact ⟨x,hx,hmax,Or.inr (Or.inl hr)⟩
  have hx₀ := ha.trans_le hx.1
  have hloc : IsLocalMax (score M D) x :=
    hmax.isLocalMax (Icc_mem_nhds (lt_of_le_of_ne hx.1 (Ne.symm hl))
      (lt_of_le_of_ne hx.2 hr))
  have hcrit : M * bump x = D := by
    have h := hloc.hasDerivAt_eq_zero (score_deriv M D hx₀)
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · exact (hx₀.ne' h).elim
  by_cases hs : x ≤ 1/2
  · exact ⟨x,hx,hmax,Or.inr (Or.inr ⟨hs,hcrit⟩)⟩
  have mono : MonotoneOn (score M D) (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy => (score_deriv M D (hx₀.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy => (score_deriv M D (hx₀.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hxy : x ≤ y := interior_subset hy
    have hy₀ := hx₀.trans_le hxy
    rw [(score_deriv M D hy₀).deriv]
    have hmono := falling (le_of_not_ge hs) ((le_of_not_ge hs).trans hxy) hxy
    exact div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hmono hM.le).trans hcrit.le))) hy₀.le
  refine ⟨b, right_mem_Icc.mpr hab, ?_, Or.inr (Or.inl rfl)⟩
  intro y hy
  exact (hmax hy).trans (mono (mem_Ici.mpr le_rfl) hx.2 hx.2)

theorem unique {M D x y : ℝ} (hM : 0 < M) (hx : x ≤ 1/2) (hy : y ≤ 1/2)
    (h : M * bump x = D) (h' : M * bump y = D) : x = y :=
  rising.injOn hx hy (mul_left_cancel₀ hM.ne' (h.trans h'.symm))

end BOC.PowerChoice

#print axioms BOC.PowerChoice.bump_deriv
#print axioms BOC.PowerChoice.rising
#print axioms BOC.PowerChoice.falling
#print axioms BOC.PowerChoice.score_deriv
#print axioms BOC.PowerChoice.candidates
#print axioms BOC.PowerChoice.unique
