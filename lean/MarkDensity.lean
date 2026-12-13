import Mathlib

open Finset MeasureTheory intervalIntegral

namespace BOC.MarkDensity

theorem short {α β c d u v κ : ℝ}
    (h : α + β + c + d < κ) (hu : 1-α-c ≤ u) (hv : 1-β-d ≤ v) :
    2-u-v < κ := by linarith

theorem flat {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : Finset ι → ℝ) (C : ℝ) (h : ∀ a ∈ s.powerset, f a = C) :
    ∑ a ∈ s.powerset, (-1 : ℝ)^a.card * f a = 0 := by
  have hd := prod_one_add (f := fun _ => (-1 : ℝ)) s
  simp only [prod_const, add_neg_cancel, zero_pow (card_ne_zero.mpr hs)] at hd
  calc
    _ = ∑ a ∈ s.powerset, (-1 : ℝ)^a.card * C := by
      exact sum_congr rfl fun a ha => by rw [h a ha]
    _ = 0 := by rw [← sum_mul, ← hd, zero_mul]

/-- Integrating out one marked coordinate. -/
theorem marginal (g h : ℝ → ℝ) (p b : ℝ)
    (hd : ∀ x, HasDerivAt g (h x) x) (hc : Continuous h) (he : g (p+1) = 0) :
    (∫ q in b..1, h (p+q)) = -g (p+b) := by
  have hh : ∀ q, HasDerivAt (fun x => g (p+x)) (h (p+q)) q := by
    intro q
    have step := (hd (p+q)).comp q ((hasDerivAt_id' q).const_add p)
    rw [mul_one] at step
    exact step
  rw [integral_eq_sub_of_hasDerivAt (fun q _ => hh q)
    ((hc.comp (continuous_const.add continuous_id')).intervalIntegrable b 1), he, zero_sub]

/-- A smooth step of unit height forces large total variation of its derivative. -/
theorem variation (f g h : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) (fa : f a = 1) (fb : f b = 0) (ga : g a = 0) (gb : g b = 0) :
    2 / (b-a) ≤ ∫ x in a..b, |h x| := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)
  obtain ⟨c, ⟨hac, hcb⟩, slope⟩ := exists_hasDerivAt_eq_slope f g hab cf.continuousOn
    (fun x _ => df x)
  have bound (u v : ℝ) (huv : u ≤ v) : |g v - g u| ≤ ∫ x in u..v, |h x| := by
    rw [← integral_eq_sub_of_hasDerivAt (fun x _ => dg x) (hc.intervalIntegrable u v)]
    exact abs_integral_le_integral_abs huv
  have h1 := bound a c hac.le
  have h2 := bound c b hcb.le
  rw [ga, sub_zero] at h1
  rw [gb, zero_sub, abs_neg] at h2
  rw [← integral_add_adjacent_intervals (hc.abs.intervalIntegrable a c)
    (hc.abs.intervalIntegrable c b)]
  apply le_trans _ (add_le_add h1 h2)
  rw [slope, fa, fb, zero_sub, abs_div, abs_neg, abs_one, abs_of_pos (sub_pos.mpr hab)]
  exact le_of_eq (by ring)

end BOC.MarkDensity

#print axioms BOC.MarkDensity.short
#print axioms BOC.MarkDensity.flat
#print axioms BOC.MarkDensity.marginal
#print axioms BOC.MarkDensity.variation
