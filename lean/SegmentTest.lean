import Mathlib

namespace BOC.SegmentTest

/-- A first crossing can be used even with an absolute error on each side.
There is no need to bound the product of the amplification factors. -/
theorem threshold {f L g : ℕ → ℝ} {N j : ℕ} {c e : ℝ}
    (hj : j ≤ N) (he : 0 ≤ e)
    (step : ∀ i < N, f (i+1) = f i + g i * (f i - L i))
    (pos : ∀ i < N, 0 ≤ g i)
    (before : ∀ i < j, L i ≤ c+e)
    (after : ∀ i, j ≤ i → i < N → c-e ≤ L i)
    (test : f j ≤ c-e) : ∀ i ≤ N, f i ≤ c+e := by
  intro i hi
  rcases le_total i j with h | h
  · by_contra! bad
    have early (m : ℕ) (hm : i ≤ m) : m ≤ j → c+e < f m := by
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => bad
      | succ m _ ih =>
        intro hs
        have hmj : m < j := hs
        have hmn := hmj.trans_le hj
        have hfm := ih hmj.le
        rw [step m hmn]
        exact hfm.trans_le (le_add_of_nonneg_right
          (mul_nonneg (pos m hmn) (sub_nonneg.mpr ((before m hmj).trans hfm.le))))
    linarith [early j h le_rfl]
  · have late (m : ℕ) (hm : j ≤ m) : m ≤ N → f m ≤ c-e := by
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => test
      | succ m hm ih =>
        intro hs
        have hmn : m < N := hs
        have hfm := ih hmn.le
        rw [step m hmn]
        exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (pos m hmn)
          (sub_nonpos.mpr (hfm.trans (after m hm hmn))))).trans hfm
    exact (late i h hi).trans (by linarith)

/-- Relative errors are harmless at any bounded level. -/
theorem band {x y c ε : ℝ} (hc : c ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (h : |y-x| ≤ ε*(1+x)) :
    (x ≤ c → y ≤ c+2*ε) ∧ (c ≤ x → c-2*ε ≤ y) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · intro hxc
    nlinarith [mul_nonneg he (sub_nonneg.mpr (hxc.trans hc))]
  · intro hcx
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hcx),
      mul_nonneg he (sub_nonneg.mpr hc)]

/-- Bound displacement of interval mass by its two nonnegative endpoint increments. -/
theorem endpoints {X Y X' Y' J D E u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v)
    (hx : X ≤ X') (hy : Y ≤ Y')
    (hxd : X'-X ≤ u*D+E) (hyd : Y'-Y ≤ u*D+E)
    (hd : v*D ≤ J+E) :
    |(X'-Y')-(X-Y)| ≤ u*((J+E)/v)+E := by
  have hle : D ≤ (J+E)/v := by
    rw [le_div_iff₀ hv, mul_comm]
    exact hd
  have hm := mul_le_mul_of_nonneg_left hle hu
  rw [abs_le]
  constructor <;> linarith

end BOC.SegmentTest

#print axioms BOC.SegmentTest.threshold
#print axioms BOC.SegmentTest.band
#print axioms BOC.SegmentTest.endpoints
