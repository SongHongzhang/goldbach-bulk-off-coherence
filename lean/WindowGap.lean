import Mathlib

open Real Finset
namespace BOC.WindowGap

/-- Logging the ratio of two positive levels gives a Lipschitz bound
when the lower one stays away from zero. -/
theorem logRatio {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : a ≤ b) :
    log b - log a ≤ (b-a)/c := by
  have ha' := hc.trans_le ha
  have hb' := ha'.trans_le hb
  rw [← log_div hb'.ne' ha'.ne']
  apply (log_le_sub_one_of_pos (div_pos hb' ha')).trans
  rw [show b/a-1 = (b-a)/a by field_simp]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hb) hc ha

/-- Two grids use a strict inequality and the same cap. The largest accepted
indices differ by at most the change of level plus one grid unit. -/
theorem lastPass {i j N : ℕ} {x y : ℝ}
    (h : y ≤ x) (hi : i ≤ N)
    (pass : 0 < i → (i:ℝ) < x) (fail : j < N → y ≤ (j:ℝ)+1) :
    (i:ℝ) - j ≤ x-y+1 := by
  by_cases hij : i ≤ j
  · have : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hh : 0 < i := by omega
  have hj : j < N := by omega
  linarith [pass hh, fail hj]

theorem maxGap {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {E : ℝ} (h : ∀ i ∈ s, f i - g i ≤ E) :
    s.sup' hs f - s.sup' hs g ≤ E := by
  rw [sub_le_iff_le_add]
  refine Finset.sup'_le hs _ ?_
  intro i hi
  linarith [h i hi, Finset.le_sup' g hi]

/-- Move a lower bound on the actual average across a near-unit factor. -/
theorem mean {C J P W r E : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hu : W ≤ 1+r) (hl : -C ≤ J) (hm : W*J - E ≤ P) :
    -P ≤ C+C*r+E := by
  linarith [mul_le_mul_of_nonneg_left hl hW, mul_le_mul_of_nonneg_left hu hC]

/-- A loss in compression plus the loss in evaluating the grid still fits
inside the comparison margin. -/
theorem transfer {J P F G C R E₁ E₂ E₃ : ℝ}
    (hJ : P-E₁ ≤ J) (hF : -P-E₂ ≤ F)
    (hG : F-E₃ ≤ G) (bound : G ≤ C-R)
    (h : E₁+E₂+E₃ ≤ R) : -C ≤ J := by
  linarith

end BOC.WindowGap

#print axioms BOC.WindowGap.logRatio
#print axioms BOC.WindowGap.lastPass
#print axioms BOC.WindowGap.maxGap
#print axioms BOC.WindowGap.mean
#print axioms BOC.WindowGap.transfer
