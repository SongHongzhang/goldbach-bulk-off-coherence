import Mathlib

namespace BOC.ThinGap

open Real Polynomial.Chebyshev

theorem quiet (d : ℤ) {t L : ℝ} (hL : 0 < L)
    (ha : 1/4 ≤ t) (hb : t ≤ L + 1/4) :
    |(T ℝ d).eval (1+2*(1/4-t)/L)| ≤ 1 := by
  apply abs_eval_T_real_le_one
  rw [abs_le]
  constructor
  · have h : -2 ≤ 2*(1/4-t)/L := (le_div_iff₀ hL).2 (by linarith)
    linarith
  · have h : 2*(1/4-t)/L ≤ 0 := (div_le_iff₀ hL).2 (by linarith)
    linarith

theorem rise (d : ℤ) {x : ℝ} (hx : 1 ≤ x) :
    Real.exp ((d:ℝ)*arcosh x)/2 ≤ (T ℝ d).eval x := by
  calc
    _ ≤ Real.cosh ((d:ℝ)*arcosh x) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-((d:ℝ)*arcosh x))]
    _ = _ := by rw [← T_real_cosh, cosh_arcosh hx]

theorem oneSide {b g e : ℝ} (hb : 0 < b) (hd : |g-e+2*b| ≤ b) :
    b ≤ e-g ∧ e-g ≤ 3*b ∧ g ≠ e := by
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  refine ⟨by linarith,by linarith,?_⟩
  intro h
  linarith

theorem mass {m r a : ℝ} (hm : 1 ≤ m) (hr : |r| ≤ 1/4)
    (ha : m/2 ≤ a) : 1/4 ≤ a+r := by
  linarith [(abs_le.mp hr).1]

theorem atZero (g : ℝ → ℂ) (h : DifferentiableAt ℝ g 0)
    (hg : g 0 = 1) (c : ℂ) :
    deriv (fun t : ℝ => (t:ℂ) * g t) 0 + (0:ℂ) * g 0 + c * 0^2 * g 0 = 1 := by
  have hd := Complex.ofRealCLM.hasDerivAt.mul h.hasDerivAt
  simpa [hg, Pi.mul_def] using hd.deriv

theorem pole (q t z : ℂ) (hz : z ≠ 0) :
    (1-1)*q + t/z*z = t := by
  rw [div_mul_cancel₀ _ hz]
  ring

theorem spread {x e : ℝ} (δ : ℝ) (h : |x-e| ≤ δ) : e-δ ≤ x := by
  linarith [(abs_le.mp h).1]

end BOC.ThinGap
#print axioms BOC.ThinGap.quiet
#print axioms BOC.ThinGap.rise
#print axioms BOC.ThinGap.oneSide
#print axioms BOC.ThinGap.mass
#print axioms BOC.ThinGap.atZero
#print axioms BOC.ThinGap.pole
#print axioms BOC.ThinGap.spread
