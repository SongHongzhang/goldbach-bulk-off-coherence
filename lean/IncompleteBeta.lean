import Mathlib

open Set MeasureTheory
noncomputable section
namespace BOC.IncompleteBeta

def integrand (p q : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (p - 1) * ((↑(1 - x) : ℂ) ^ (q - 1))

def weight (p q : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ p * ((↑(1 - x) : ℂ) ^ q)

def denom (p q : ℂ) (R x : ℝ) : ℂ :=
  p - (p + q) * x + 2 * R

theorem weight_deriv {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) {x : ℝ}
    (hx : 0 < x) (hy : x < 1) :
    HasDerivAt (weight p q) ((p - (p+q)*x) * integrand p q x) x := by
  have hn := (sub_pos.mpr hy).ne'
  have h : HasDerivAt (fun y : ℝ => (↑(1-y) : ℂ) ^ q)
      (-(q * (↑(1-x) : ℂ) ^ (q-1))) x := by
    convert! (hasDerivAt_ofReal_cpow_const hn hq).scomp x
      ((hasDerivAt_id' x).const_sub (1 : ℝ)) using 1
    simp
  unfold weight integrand
  convert! (hasDerivAt_ofReal_cpow_const hx.ne' hp).mul h using 1
  have cp (z r : ℂ) (hz : z ≠ 0) : z^r = z^(r-1)*z := by
    rw [← show z^(r-1+1) = z^(r-1)*z by rw [Complex.cpow_add _ _ hz, Complex.cpow_one],
      sub_add_cancel]
  rw [cp _ p (Complex.ofReal_ne_zero.mpr hx.ne'), cp _ q (Complex.ofReal_ne_zero.mpr hn)]
  push_cast
  ring

theorem denom_ne {p q : ℂ} (hp : 0 ≤ p.re) (hq : q.re ≤ 1)
    {R x : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) (hy : x ≤ 1) :
    denom p q R x ≠ 0 := by
  suffices R ≤ (denom p q R x).re from
    fun h => by rw [h, Complex.zero_re] at this; linarith
  simp [denom]
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hy)]

theorem quotient_deriv {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    {R x : ℝ} (hx : 0 < x) (hy : x < 1) (h : denom p q R x ≠ 0) :
    HasDerivAt (fun y => weight p q y / denom p q R y)
      (integrand p q x - 2*R*integrand p q x / denom p q R x
        + (p+q)*weight p q x / (denom p q R x)^2) x := by
  have hd : HasDerivAt (denom p q R) (-(p+q)) x := by
    unfold denom
    simpa using
      (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (p+q)).const_sub p).add_const
        (2*(R:ℂ))
  convert! (weight_deriv hp hq hx hy).div hd h using 1
  field_simp
  unfold denom
  ring

/-- The smoothed integration by parts formula on any interior interval. -/
theorem smooth {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hp₀ : 0 ≤ p.re) (hq₁ : q.re ≤ 1)
    {a b R : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) (hR : 1 ≤ R) :
    (∫ x in a..b, integrand p q x) =
    weight p q b / denom p q R b - weight p q a / denom p q R a +
      (∫ x in a..b, 2*R*integrand p q x / denom p q R x) -
      (∫ x in a..b, (p+q)*weight p q x / (denom p q R x)^2) := by
  have sub : ∀ x ∈ uIcc a b, 0 < x ∧ x < 1 := by
    rw [uIcc_of_le hab]
    exact fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have nz : ∀ x ∈ uIcc a b, denom p q R x ≠ 0 :=
    fun x h => denom_ne hp₀ hq₁ hR (sub x h).1.le (sub x h).2.le
  have hd : ContinuousOn (denom p q R) (uIcc a b) := by unfold denom; fun_prop
  have hw : ContinuousOn (weight p q) (uIcc a b) :=
    fun x h => (weight_deriv hp hq (sub x h).1 (sub x h).2).continuousAt.continuousWithinAt
  have hg : ContinuousOn (integrand p q) (uIcc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact (((hasDerivAt_id' x).differentiableAt).ofReal_cpow_const (p-1) (sub x hx).1.ne').continuousAt.mul
      ((((hasDerivAt_id' x).differentiableAt).const_sub (1:ℝ)).ofReal_cpow_const
        (q-1) (sub_pos.mpr (sub x hx).2).ne').continuousAt
  have hi := hg.intervalIntegrable (μ := volume)
  have hj : IntervalIntegrable (fun x => 2*R*integrand p q x / denom p q R x) volume a b := (((continuousOn_const (c := (2:ℂ)*R)).mul hg).div hd nz).intervalIntegrable
    (μ := volume)
  have hk : IntervalIntegrable (fun x => (p+q)*weight p q x / (denom p q R x)^2) volume a b := (((continuousOn_const (c := p+q)).mul hw).div (hd.pow 2)
    (fun x h => pow_ne_zero _ (nz x h))).intervalIntegrable (μ := volume)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x h => quotient_deriv hp hq (sub x h).1 (sub x h).2 (nz x h))
    ((hi.sub hj).add hk)
  rw [intervalIntegral.integral_add (hi.sub hj) hk, intervalIntegral.integral_sub hi hj] at e
  rw [← e]
  abel

theorem denom_sq {p q : ℂ} (hp : 0 ≤ p.re) (hq : q.re ≤ 1)
    {R x : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) (hy : x ≤ 1) :
    R^2 + (p.im - (p.im + q.im)*x)^2 ≤ ‖denom p q R x‖^2 := by
  have hr : R ≤ (denom p q R x).re := by
    simp [denom]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hy)]
  have hi : (denom p q R x).im = p.im - (p.im + q.im)*x := by simp [denom]
  rw [← hi]
  nlinarith [Complex.sq_norm_sub_sq_im (denom p q R x)]

/-- An integrated bound that is uniform in the location of the resonance. -/
theorem poisson (a b t s R : ℝ) (hs : s ≠ 0) (hr : 0 < R) :
    |∫ x in a..b, 1 / (R^2 + (t - s*x)^2)| ≤ Real.pi / (|s| * R) := by
  have h (x : ℝ) : HasDerivAt (fun y => -Real.arctan ((t-s*y)/R)/(s*R))
      (1/(R^2+(t-s*x)^2)) x := by
    have d := (((hasDerivAt_id' x).const_mul s).const_sub t).div_const R
    convert! d.arctan.neg.div_const (s*R) using 1
    have hn : R^2 + (t-s*x)^2 ≠ 0 := by positivity
    field_simp
  have hc : Continuous (fun x : ℝ => 1/(R^2+(t-s*x)^2)) :=
    (continuous_const (y := (1 : ℝ))).div
      (show Continuous (fun x : ℝ => R^2+(t-s*x)^2) by fun_prop) (fun x => by dsimp; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b), ← sub_div, abs_div, abs_mul, abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan ((t-s*a)/R),
    Real.arctan_lt_pi_div_two ((t-s*a)/R), Real.neg_pi_div_two_lt_arctan ((t-s*b)/R),
    Real.arctan_lt_pi_div_two ((t-s*b)/R)]

end BOC.IncompleteBeta
#print axioms BOC.IncompleteBeta.weight_deriv
#print axioms BOC.IncompleteBeta.denom_ne
#print axioms BOC.IncompleteBeta.quotient_deriv
#print axioms BOC.IncompleteBeta.smooth
#print axioms BOC.IncompleteBeta.denom_sq
#print axioms BOC.IncompleteBeta.poisson
