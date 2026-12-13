import Power
import Shift

noncomputable section
namespace BOC
open MeasureTheory Filter

def height (n : ℕ) : ℝ := 1 / (2304 * (1 + Real.log n ^ 2))
def smallPart (n : ℕ) (t : ℝ) : ℝ :=
  max (-(height n)) (min (height n) (1 - kernel n t))
def loss (n : ℕ) (s : Set ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, s.indicator (fun u => (smallPart n u:ℂ) * tone n n u) t).re
def clipped (n : ℕ) (s : Set ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, sᶜ.indicator (fun u =>
    ((1 - kernel n u - smallPart n u : ℝ):ℂ) * wave n (high n) u *
    wave n (high n) u * phase (-(n:ℝ)*u)) t).re

theorem height_nonneg (n : ℕ) : 0 ≤ height n := by unfold height; positivity

theorem small_le (n : ℕ) (t : ℝ) : |smallPart n t| ≤ height n := by
  have h := height_nonneg n
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem continuous_small (n : ℕ) : Continuous (smallPart n) := by
  unfold smallPart kernel
  fun_prop

theorem abs_loss (n : ℕ) (hn : 1 ≤ n) {s : Set ℝ} (hs : MeasurableSet s) :
    |loss n s| ≤ height n * (Real.log n * (Real.log 4 * n)) := by
  let f (t : ℝ) := (smallPart n t:ℂ) * tone n n t
  have hc : Continuous f :=
    (Complex.continuous_ofReal.comp (continuous_small n)).mul (continuous_tone n n)
  have hb (t : ℝ) : ‖s.indicator f t‖ ≤ height n * ‖wave n (high n) t‖ ^ 2 := by
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht]
      simp only [f, tone, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, ← sq, norm_pow]
      exact mul_le_mul_of_nonneg_right (small_le n t) (sq_nonneg _)
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact mul_nonneg (height_nonneg n) (sq_nonneg _)
  calc
    _ ≤ ‖∫ t in (0:ℝ)..1, s.indicator f t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t in (0:ℝ)..1, ‖s.indicator f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0:ℝ)..1, height n * ‖wave n (high n) t‖ ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one (on_arc hs hc).norm
        ((continuous_const.mul ((continuous_wave n (high n)).norm.pow 2)).intervalIntegrable _ _)
        (fun t _ => hb t)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (power_le n hn) (height_nonneg n)

theorem clipped_eq (n : ℕ) (hn : 2 ≤ n) {s : Set ℝ} (hs : MeasurableSet s) :
    clipped n s = weighted n n - avg n (weighted n) -
      (coeff s n n - avg n (coeff s n)) - loss n sᶜ := by
  have hk : Continuous (fun t => 1 - kernel n t) := by unfold kernel; fun_prop
  have hc (v : ℝ → ℝ) (hv : Continuous v) :
      IntervalIntegrable (sᶜ.indicator (fun u => (v u:ℂ) * tone n n u)) volume 0 1 :=
    on_arc hs.compl ((Complex.continuous_ofReal.comp hv).mul (continuous_tone n n))
  rw [← split_coeff n hn hs]
  unfold clipped loss
  rw [← Complex.sub_re, ← intervalIntegral.integral_sub (hc _ hk) (hc _ (continuous_small n))]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  by_cases ht : t ∈ s
  · simp [ht]
  · simp only [Set.indicator_of_mem (Set.mem_compl ht), Complex.ofReal_sub, tone]
    ring

theorem eventually_budget (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, height n * (Real.log n * (Real.log 4 * n)) ≤ budget η n := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (5 * Real.log 4 / η)),
    ht.eventually (eventually_ge_atTop 0)] with n hn h
  have hh := (div_le_iff₀ hη).mp hn
  have ha : height n * (Real.log n * Real.log 4) ≤ η / 5 := by
    unfold height
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hh h, mul_nonneg hη.le (sq_nonneg (Real.log n))]
  calc
    _ = height n * (Real.log n * Real.log 4) * n := by ring
    _ ≤ η / 5 * n := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by unfold budget; ring

theorem clip_error (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (η : ℝ) (hη : 0 < η) :
    ClipError η weighted (fun n => coeff (B n) n) (fun n => clipped n (B n)) := by
  unfold ClipError
  filter_upwards [eventually_ge_atTop 2, eventually_budget η hη] with n hn he
  intro _
  rw [clipped_eq n hn (hB n)]
  exact sub_le_sub_left ((le_abs_self _).trans ((abs_loss n (by omega) (hB n).compl).trans he)) _

def width (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2
def major (n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ width n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a:ℝ)/q| ≤ (width n:ℝ) / ((q:ℝ)*n)}

theorem measurable_major (n : ℕ) : MeasurableSet (major n) := by
  simp only [major, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (isClosed_le (by fun_prop) continuous_const).measurableSet)))

theorem from_two (ha : ∃ η : ℝ, 0 < η ∧ InteriorGoal η)
    (hm : ∀ η : ℝ, 0 < η → MajorError η (fun n => coeff (major n) n)) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ clipped n (major n) := by
  obtain ⟨η, hη, h⟩ := ha
  exact assemble_inner η hη _ _ h (hm η hη) (clip_error major measurable_major η hη)

end BOC
#print axioms BOC.abs_loss
#print axioms BOC.clipped_eq
#print axioms BOC.eventually_budget
#print axioms BOC.clip_error
#print axioms BOC.measurable_major
#print axioms BOC.from_two
