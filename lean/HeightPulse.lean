import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace BOC.HeightPulse

theorem pulse (p u v c d : ℤ) :
    (p*u-1)*c-(p*v-1)*d = p*(u*c-v*d)-(c-d) := by ring

theorem separated (a b j : ℕ) (h : a ≠ j*b) :
    a+1 ≤ j*b ∨ j*b+1 ≤ a := by omega

theorem incident (edges comp v : ℕ) (h : 2*comp ≤ v)
    (hf : edges+comp=v) : v ≤ 2*edges := by omega

theorem lossOfRank (r k a : ℕ) (hk : k ≤ r+a) (ha : 2*a ≤ k) :
    k ≤ 2*r := by omega

theorem count (I : Type) (S : Finset I) (f : I → ℝ) (c : ℝ) :
    2*c*(∑ i ∈ S, f i) ≤ (∑ i ∈ S, (f i)^2)+S.card*c^2 := by
  have h : (∑ i ∈ S, 2*c*f i) ≤ ∑ i ∈ S, ((f i)^2+c^2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (f i-c)]
  simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul] using h

theorem commonPart (x y : ℝ) :
    2*x*(x-y) = (x-y)^2+x^2-y^2 := by ring

theorem meanEnergy (I : Type) (S : Finset I) (f g : I → ℝ)
    (h : (∑ i ∈ S, (f i)^2) = ∑ i ∈ S, (g i)^2) :
    2*(∑ i ∈ S, f i*(f i-g i)) = ∑ i ∈ S, (f i-g i)^2 := by
  simp_rw [Finset.mul_sum, ← mul_assoc, commonPart, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h, add_sub_cancel_right]

theorem halfLower (e m t h : ℝ) (hm : 0 < m)
    (he : 0 < e) (ht : 0 < t) (hx : e^2 ≤ 4*m*t*h)
    (hu : 2*m*t ≤ e) : e ≤ 2*h := by
  have hh : 0 ≤ h := by
    by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 4*m*t by positivity) hn]
  nlinarith [mul_le_mul_of_nonneg_right hu hh]

theorem tailMean (e r w : ℝ) (hw : 0 < w) (hr : 2*w ≤ r) :
    (e/(2*(r-w))) * (2*(r-w)) = e := by
  have h : 0 < 2*(r-w) := by linarith
  exact div_mul_cancel₀ _ h.ne'

theorem deficit (x d : ℝ) (hx : x ≤ 1/2+d) :
    1/2-d ≤ 1-x := by linarith

#print axioms pulse
#print axioms separated
#print axioms incident
#print axioms lossOfRank
#print axioms count
#print axioms commonPart
#print axioms meanEnergy
#print axioms halfLower
#print axioms tailMean
#print axioms deficit

end BOC.HeightPulse
