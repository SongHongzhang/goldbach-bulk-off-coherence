import Mathlib

namespace BOC.HeightPochard

open Finset

theorem gapForces (b x r u : ℝ) (hr : 0 < r)
    (h : x + r/2 ≤ b) (hu : u ≤ r) : x-r < b-u := by linarith

theorem afterGap (b x r t p : ℝ) (hb : b ≤ x + 2*r)
    (hp : 2*r + 2*t ≤ p) : b-p ≤ x-2*t := by linarith

theorem restrictedMass (s : Finset ℕ) (f : ℕ → ℝ) (r : ℝ)
    (h : ∀ i ∈ s, r ≤ f i) :
    (s.card:ℝ)*r ≤ ∑ i ∈ s, f i := by
  simpa using (sum_le_sum h)

theorem logScale (c a b t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (ha : a ≤ b*t) (hb : 16*c*b ≤ 1) : 2*c*a ≤ t/8 := by
  calc
    _ ≤ 2*c*(b*t) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hb ht]

theorem signSplit (u v e r : ℝ) (he : |e| ≤ v/4)
    (hu : |u| ≤ v/4) (hr : r=u-v+e) : r ≤ -v/2 := by
  linarith [(abs_le.mp he).2, (abs_le.mp hu).2]

theorem signFlip (u v e r : ℝ) (he : |e| ≤ v/4)
    (hu : |u| ≤ v/4) (hr : r=u+v+e) : v/2 ≤ r := by
  linarith [(abs_le.mp he).1, (abs_le.mp hu).1]

theorem vectorLower (s : Finset ℕ) (x y : ℕ → ℝ) (t : ℝ)
    (h : t ≤ |∑ i ∈ s, (x i-y i)|) :
    t ≤ ∑ i ∈ s, |x i-y i| := h.trans (abs_sum_le_sum_abs _ _)

#print axioms gapForces
#print axioms afterGap
#print axioms restrictedMass
#print axioms logScale
#print axioms signSplit
#print axioms signFlip
#print axioms vectorLower

end BOC.HeightPochard
