import Mathlib

namespace BOC.GridBand

open Finset

theorem nodes {ι : Type*} (s : Finset ι) (q : ℝ → ℝ) (r : ι → ℝ)
    (h : ∀ i ∈ s, q 0 ≠ q (r i)) :
    (∏ i ∈ s, (q 0 - q (r i))/(q 0 - q (r i))) = 1 := by
  apply prod_eq_one
  intro i hi
  exact div_self (sub_ne_zero.mpr (h i hi))

theorem vanish {ι : Type*} (s : Finset ι) (q : ℝ → ℝ) (r : ι → ℝ)
    {k : ι} (hk : k ∈ s) :
    (∏ i ∈ s, (q (r k) - q (r i))/(q 0 - q (r i))) = 0 := by
  exact prod_eq_zero hk (by simp)

theorem double {u : ℝ} {p : ℝ → ℝ} {w : ℝ → ℂ}
    (hp : DifferentiableAt ℝ p u) (hw : DifferentiableAt ℝ w u) (hz : p u = 0) :
    HasDerivAt (fun t => (p t:ℂ)^2 * w t) 0 u := by
  have hg := hp.hasDerivAt.ofReal_comp
  have h := (hg.pow 2).mul hw.hasDerivAt
  simpa [hz, Pi.mul_def] using h

theorem small {x q r : ℝ} (hx : |x| ≤ 1) (hr : 1 ≤ r) (hb : r ≤ 50)
    (hq : 170 ≤ q) : |(x-r)/(q-r)| ≤ 1/2 := by
  rw [abs_div, abs_of_pos (by linarith : 0 < q-r)]
  rw [div_le_iff₀ (by linarith), abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  constructor <;> linarith

theorem mesh {S E c : ℝ} (hs : 0 ≤ S) (hc : c ≤ 1/2)
    (h : S ≤ 2*E+c*S) : S ≤ 4*E := by
  nlinarith

theorem extrapolate {R a : ℝ} (ha : 0 < a) (hr : 2*a ≤ R) :
    R * (2*((R+a)/(R-a)-1)) ≤ 8*a := by
  have hp : 0 < R-a := by linarith
  field_simp
  nlinarith

theorem cost {K W a b M : ℝ} (hw : 0 < W) (ha : 0 < a)
    (hb : 0 < b) (hk : 2*W*a*b ≤ K) (h : K^2 ≤ W*a*b*(K+M)) :
    K^2/(2*W*a*b) ≤ M := by
  rw [div_le_iff₀ (by positivity : 0 < 2*W*a*b)]
  have h₁ : 0 ≤ K := le_trans (by positivity) hk
  nlinarith only [h,mul_le_mul_of_nonneg_right hk h₁]

end BOC.GridBand
#print axioms BOC.GridBand.nodes
#print axioms BOC.GridBand.vanish
#print axioms BOC.GridBand.double
#print axioms BOC.GridBand.small
#print axioms BOC.GridBand.mesh
#print axioms BOC.GridBand.extrapolate
#print axioms BOC.GridBand.cost
