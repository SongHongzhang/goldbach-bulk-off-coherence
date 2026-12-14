import Mathlib

namespace BOC.GammaSquare
open Complex
open scoped ComplexConjugate

theorem gamma {t : ℝ} (ht : 0 < t) :
    ‖Gamma (1 + (t : ℂ) * I)‖ ^ 2 = Real.pi * t / Real.sinh (Real.pi * t) := by
  have hc : conj (1 + (t : ℂ) * I) = 1 - (t : ℂ) * I := by
    simp [sub_eq_add_neg]
  have hn : (t : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.ne') I_ne_zero
  apply ofReal_injective
  rw [← normSq_eq_norm_sq, ← mul_conj, ← Gamma_conj, hc, add_comm 1,
    Gamma_add_one _ hn, mul_assoc, Gamma_mul_Gamma_one_sub,
    ← mul_assoc, sin_mul_I, ofReal_div, ofReal_sinh, ofReal_mul]
  rw [← mul_div_assoc, mul_right_comm, mul_div_mul_right _ _ I_ne_zero, mul_comm (t : ℂ)]

theorem beta {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖betaIntegral (1 + (t : ℂ) * I) (1 + (u : ℂ) * I)‖ ^ 2 =
      Real.pi * t * u * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) +
        Real.cosh (Real.pi * u) / Real.sinh (Real.pi * u)) /
        ((t + u) * (1 + (t + u)^2)) := by
  have hadd : 1 + (t : ℂ) * I + (1 + (u : ℂ) * I) = 1 + ((t + u : ℝ) : ℂ) * I + 1 := by
    rw [ofReal_add]
    ring
  have hz : 1 + ((t + u : ℝ) : ℂ) * I ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have hn : ‖1 + ((t + u : ℝ) : ℂ) * I‖ ^ 2 = 1 + (t + u)^2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [sq]
  rw [betaIntegral_eq_Gamma_mul_div _ _ (by simp) (by simp), hadd, Gamma_add_one _ hz,
    norm_div, norm_mul, norm_mul, div_pow, mul_pow, mul_pow, hn, gamma ht, gamma hu,
    gamma (add_pos ht hu)]
  have ht' : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have hu' : 0 < Real.sinh (Real.pi * u) := Real.sinh_pos_iff.mpr (by positivity)
  have h' : 0 < Real.sinh (Real.pi * (t + u)) := Real.sinh_pos_iff.mpr (by positivity)
  field_simp
  rw [mul_add Real.pi t u, Real.sinh_add]
  ring

end BOC.GammaSquare

#print axioms BOC.GammaSquare.gamma
#print axioms BOC.GammaSquare.beta

namespace BOC.GammaAntitone
open Complex

theorem seq {z w : ℂ} (hz : 0 < z.re) (hr : z.re = w.re)
    (hi : |w.im| ≤ |z.im|) (n : ℕ) :
    ‖GammaSeq z n‖ ≤ ‖GammaSeq w n‖ := by
  have hw : 0 < w.re := hr ▸ hz
  rw [GammaSeq, GammaSeq, norm_div, norm_div, norm_mul, norm_mul,
    norm_natCast_cpow_of_re_ne_zero n hz.ne', norm_natCast_cpow_of_re_ne_zero n hw.ne',
    hr, norm_prod, norm_prod]
  apply div_le_div_of_nonneg_left (by positivity)
  · refine Finset.prod_pos fun j _ => lt_of_lt_of_le ?_ (re_le_norm _)
    rw [add_re, natCast_re]
    exact add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg _)
  · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply, add_re, add_re, hr, add_im, add_im, natCast_im, add_zero,
      add_zero]
    exact add_le_add le_rfl (by simpa only [sq] using sq_le_sq.mpr hi)

theorem antitone {z w : ℂ} (hz : 0 < z.re) (hr : z.re = w.re)
    (hi : |w.im| ≤ |z.im|) :
    ‖Gamma z‖ ≤ ‖Gamma w‖ := by
  exact le_of_tendsto_of_tendsto' (GammaSeq_tendsto_Gamma z).norm
    (GammaSeq_tendsto_Gamma w).norm (seq hz hr hi)

theorem beta {z w : ℂ} (hz : 0 < z.re) (hw : w.re = 1)
    (hi : |(z+w).im| ≤ |z.im|) :
    ‖betaIntegral z w‖ * ‖z‖ ≤ ‖Gamma w‖ := by
  have h := antitone (z := z+1) (w := z+w)
    (by rw [add_re, one_re]; exact add_pos hz one_pos)
    (by rw [add_re, add_re, hw, one_re]) (by simpa using hi)
  have hne : z ≠ 0 := by
    intro h0
    simp [h0] at hz
  rw [Gamma_add_one z hne, norm_mul] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hz))
  calc
    ‖Gamma z‖ * (‖betaIntegral z w‖ * ‖z‖) =
      ‖z‖ * ‖Gamma z‖ * ‖betaIntegral z w‖ := by ring
    _ ≤ ‖Gamma (z+w)‖ * ‖betaIntegral z w‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖Gamma z‖ * ‖Gamma w‖ := by
      rw [← norm_mul, ← Gamma_mul_Gamma_eq_betaIntegral hz (by rw [hw]; exact one_pos), norm_mul]

theorem opposite {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    ‖betaIntegral (1 + t * I) (1 - u * I)‖ * ‖(1 : ℂ) + t * I‖ ≤ ‖Gamma (1 - u * I)‖ := by
  apply beta (by simp) (by simp)
  simpa [← sub_eq_add_neg, abs_of_nonneg (sub_nonneg.mpr hut), abs_of_nonneg (hu.trans hut)]
    using (sub_le_self t hu)

end BOC.GammaAntitone
#print axioms BOC.GammaAntitone.seq
#print axioms BOC.GammaAntitone.antitone
#print axioms BOC.GammaAntitone.beta
#print axioms BOC.GammaAntitone.opposite

namespace BOC.BetaHeight
open Real

theorem cothBound {x : ℝ} (hx : 0 < x) :
    cosh x / sinh x ≤ 1 + 1 / x := by
  have hs := sinh_pos_iff.mpr hx
  have h₁ : cosh x ≤ sinh x + 1 := by
    rw [cosh_eq, sinh_eq]
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)]
  calc
    _ ≤ (sinh x + 1) / sinh x := div_le_div_of_nonneg_right h₁ hs.le
    _ = 1 + 1 / sinh x := by rw [add_div, div_self hs.ne']
    _ ≤ _ := by gcongr; exact self_le_sinh_iff.mpr hx.le

theorem ratio {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    2 * π * t * u / (t + u)^3 ≤ 8 * π / (27*t) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ 2 * π * (2*u-t)^2 * (u + 4*t) := by positivity
  linarith

theorem bound {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    π*t*u*(cosh (π*t)/sinh (π*t) + cosh (π*u)/sinh (π*u)) /
      ((t+u)*(1+(t+u)^2)) ≤ 1/t^2 + 8*π/(27*t) := by
  have h₁ := cothBound (show 0 < π*t by positivity)
  have h₂ := cothBound (show 0 < π*u by positivity)
  calc
    _ ≤ π*t*u*((1+1/(π*t)) + (1+1/(π*u))) / ((t+u)*(1+(t+u)^2)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add h₁ h₂) (by positivity)) (by positivity)
    _ ≤ π*t*u*((1+1/(π*t)) + (1+1/(π*u))) / ((t+u)*(t+u)^2) := by
      gcongr
      linarith
    _ = 1/(t+u)^2 + 2*π*t*u/(t+u)^3 := by
      have hp := pi_pos
      field_simp
      ring
    _ ≤ _ := add_le_add (by gcongr; linarith) (ratio ht hu)

theorem same {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖Complex.betaIntegral (1 + (t : ℂ) * Complex.I) (1 + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      1/t^2 + 8*π/(27*t) := by
  rw [BOC.GammaSquare.beta ht hu]
  exact bound ht hu

theorem different {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    ‖Complex.betaIntegral (1 + (t : ℂ) * Complex.I) (1 - (u : ℂ) * Complex.I)‖ ^ 2 *
      (1+t^2) ≤ 1 := by
  have he := BOC.GammaAntitone.opposite hu hut
  have hg := BOC.GammaAntitone.antitone (z := 1 - (u : ℂ) * Complex.I)
    (w := 1) (by simp) (by simp) (by simp)
  rw [Complex.Gamma_one, norm_one] at hg
  have hn : ‖1 + (t : ℂ) * Complex.I‖ ^ 2 = 1 + t^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [← hn, ← mul_pow]
  exact pow_le_one₀ (by positivity) (he.trans hg)

end BOC.BetaHeight

#print axioms BOC.BetaHeight.cothBound
#print axioms BOC.BetaHeight.ratio
#print axioms BOC.BetaHeight.bound
#print axioms BOC.BetaHeight.same
#print axioms BOC.BetaHeight.different
