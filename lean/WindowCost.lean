import Mathlib

namespace BOC.WindowCost

open Real Polynomial Polynomial.Chebyshev

theorem extremal {n : ℕ} {P : ℝ[X]} {x : ℝ} (hx : 1 ≤ x)
    (hdeg : P.degree ≤ n) (hb : ∀ y ∈ Set.Icc (-1) 1, |P.eval y| ≤ 1) :
    |P.eval x| ≤ Real.exp (n * arcosh x) := by
  have hneg : ∀ y ∈ Set.Icc (-1) 1, |(-P).eval y| ≤ 1 := by
    intro y hy
    simpa using hb y hy
  have hp := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx hdeg hb
  have hm := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx
    (show (-P).degree ≤ n by simpa using hdeg) hneg
  simp only [Function.iterate_zero_apply, eval_neg] at hp hm
  have h : |P.eval x| ≤ (T ℝ n).eval x := abs_le.mpr ⟨by linarith,hp⟩
  apply h.trans
  calc
    _ = Real.cosh (n * arcosh x) := by
      conv => lhs; rw [← cosh_arcosh hx, T_real_cosh]
      simp
    _ ≤ _ := by
      have hz : 0 ≤ (n : ℝ) * arcosh x := mul_nonneg (by positivity) (arcosh_nonneg hx)
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (neg_le_self hz)]

theorem edge {x : ℝ} (hx : 1 ≤ x) : arcosh x ^ 2 ≤ 2*(x-1) := by
  have h := Real.arcosh_nonneg hx
  have hh : 0 ≤ arcosh x / 2 := by linarith
  have hs := pow_le_pow_left₀ hh (Real.self_le_sinh_iff.mpr hh) 2
  have ht := Real.cosh_two_mul (arcosh x/2)
  rw [show 2*(arcosh x/2) = arcosh x by ring, Real.cosh_arcosh hx, Real.cosh_sq] at ht
  nlinarith

theorem interval {R : ℝ} (hr : 2 ≤ R) :
    R * arcosh ((R+1)/(R-1)) ^ 2 ≤ 8 := by
  have hp : 0 < R-1 := by linarith
  have hx : 1 ≤ (R+1)/(R-1) := (le_div_iff₀ hp).2 (by linarith)
  apply (mul_le_mul_of_nonneg_left (edge hx) (by linarith : 0 ≤ R)).trans
  field_simp
  linarith

theorem absorb {A E K q : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (hk : 1 ≤ K) (hq : 0 ≤ q) (h : A ≤ (K+1)*(E+q*A))
    (ht : 4*K*q ≤ 1) : A ≤ 4*K*E := by
  have hq' := mul_le_mul_of_nonneg_right hk hq
  have h₁ : (K+1)*q ≤ 1/2 := by linarith
  nlinarith only [h, mul_le_mul_of_nonneg_right h₁ ha, mul_le_mul_of_nonneg_right hk he]

theorem width {m z b : ℝ} (hm : 1 ≤ m)
    (h : z * m ≤ 3*(b*m^2+1)) : z ≤ 3*b*m + 3/m := by
  have hp : 0 < m := by linarith
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hp]
  linarith

theorem size {k b y : ℝ} (hb : 0 < b) (hk : 2*b ≤ k)
    (h : k^2 ≤ b*(k+y)) : k^2/(2*b) ≤ y := by
  rw [div_le_iff₀ (by positivity : 0 < 2*b)]
  nlinarith

end BOC.WindowCost
#print axioms BOC.WindowCost.extremal
#print axioms BOC.WindowCost.edge
#print axioms BOC.WindowCost.interval
#print axioms BOC.WindowCost.absorb
#print axioms BOC.WindowCost.width
#print axioms BOC.WindowCost.size
