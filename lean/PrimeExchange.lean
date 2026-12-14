import Mathlib

open Real Set

noncomputable section
namespace BOC.PrimeExchange

def price (x : ℝ) := (x-1)^2 * log x / (x*(x-2))

/-- The prime 3 sits outside the real interval used in the derivative test. -/
theorem first : price 3 ≤ price 4 := by
  have h := Real.log_le_log (by positivity : 0 < (3:ℝ)^32)
    (by norm_num : (3:ℝ)^32 ≤ 4^27)
  rw [Real.log_pow, Real.log_pow] at h
  unfold price
  norm_num at h ⊢
  linarith

theorem increasing : MonotoneOn price (Ici 4) := by
  have hd (x : ℝ) (hx : 4 ≤ x) : HasDerivAt price
      ((x-1)*((x-1)*(x-2)-2*log x)/(x*(x-2))^2) x := by
    have h : 0 < x := by linarith
    have h' : 0 < x-2 := by linarith
    have d := ((((hasDerivAt_id' x).sub_const 1).pow 2).mul
      (Real.hasDerivAt_log h.ne')).div
      ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const 2)) (mul_pos h h').ne'
    convert d using 1
    · rfl
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 4)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' : 4 ≤ x := interior_subset hx
  rw [(hd x hx').deriv]
  exact div_nonneg (mul_nonneg (by linarith)
    (by nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)])) (sq_nonneg _)

theorem ordered {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) :
    price p ≤ price q := by
  have hq : 4 ≤ (q:ℝ) := by exact_mod_cast (show 4 ≤ q by omega)
  by_cases h : p = 3
  · subst p
    rw [Nat.cast_ofNat]
    exact first.trans (increasing (show (4:ℝ) ∈ Ici 4 from mem_Ici.mpr le_rfl) hq hq)
  have hp' : 4 ≤ (p:ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
  exact increasing hp' hq (by exact_mod_cast hpq.le)

/-- Exact marginal gain for adding one prime.
U and V are the two values at the shifted cutoffs. -/
theorem marginal {p B U V W a D : ℝ} (hp : 2 < p) :
    B * (1-1/(p-1)^2)⁻¹ * (U+V/(p-1)-(1-a)*(W*p/(p-1))) -
      B*(D-(1-a)*W) =
    (B*(D-(1-a)*W) -
      B*((p-1)^2/p*(D-U)+(p-1)/p*(D-V)))/(p-2) := by
  have h : 0 < p := by linarith
  have h' : 0 < p-2 := by linarith
  have h'' : 0 < p-1 := by linarith
  rw [show (1-1/(p-1)^2)⁻¹ = (p-1)^2/(p*(p-2)) by
    rw [inv_eq_iff_eq_inv, inv_div]
    field_simp
    ring]
  field_simp
  ring

/-- When the larger prime helps, the smaller one helps up to the price error. -/
theorem swap {p q F U V ε : ℝ} (hp : 2 < p) (hpq : p ≤ q)
    (h : V ≤ F) (hcost : U ≤ V + ε) :
    (F-V)/(q-2) ≤ (F-U)/(p-2) + ε/(p-2) := by
  rw [← add_div]
  have hd : 0 < p-2 := by linarith
  exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hd (by linarith)).trans
    (div_le_div_of_nonneg_right (by linarith) hd.le)

end BOC.PrimeExchange

#print axioms BOC.PrimeExchange.first
#print axioms BOC.PrimeExchange.increasing
#print axioms BOC.PrimeExchange.ordered
#print axioms BOC.PrimeExchange.marginal
#print axioms BOC.PrimeExchange.swap
