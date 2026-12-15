import Mathlib

namespace BOC.SmithCut

open Finset

theorem envelope {ι : Type*} (I : Finset ι) (e u : ι → ℕ) (k d : ℕ) :
    (I.sup fun i => min k (e i) - u i) ≤ d ↔
    ∀ i ∈ I, min k (e i) ≤ d + u i := by
  simp [Finset.sup_le_iff]

theorem before (s k u : ℕ) (hs : k - u ≤ s) : k - 2*s ≤ u := by omega

theorem stable (s k e u : ℕ) (hs : min k e - u ≤ s)
    (he : k ≥ e) (hu : s ≤ e - u) : s = e - u := by omega

theorem covered (s k r : ℕ) (hs : s ≤ k) (hr : k - 2*s ≤ r) :
    k-s ≤ s+r := by omega

theorem joining (k r s t u : ℕ) (hs : s ≤ t) (hk : k - 2*s ≤ r)
    (hu : r ≤ u) : min k (2*t+r) = min k (2*t+u) := by omega

theorem high (k s u : ℕ) (hk : s ≤ k) : min (k-s) u + s = min k (s+u) := by
  omega

theorem dets (z : ℤ) :
    216 * (31+z) - (21*(12*21-6*12)+12*(21*12-6*21)) = 1404+216*z := by
  ring

theorem flip :
    0 < 2*(3/4:ℚ)-1-(3/4:ℚ)^3 ∧ 2*(1/3:ℚ)-1-(1/3:ℚ)^3 < 0 := by
  norm_num

theorem oneBlock (b r : ℤ) :
    b^2 * (2*r) - b*b = b^2*(2*r-1) ∧ b^2*0-b*b = -b^2 := by
  constructor <;> ring

end BOC.SmithCut
#print axioms BOC.SmithCut.envelope
#print axioms BOC.SmithCut.before
#print axioms BOC.SmithCut.stable
#print axioms BOC.SmithCut.covered
#print axioms BOC.SmithCut.joining
#print axioms BOC.SmithCut.high
#print axioms BOC.SmithCut.dets
#print axioms BOC.SmithCut.flip
#print axioms BOC.SmithCut.oneBlock
