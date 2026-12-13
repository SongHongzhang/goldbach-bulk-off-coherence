import Mathlib

open Real Finset

namespace BOC.ArcWings

theorem slope {x r : ℝ} (hx : 0 < x) (hr : x < r) (v w : ℝ) :
    HasDerivAt (fun u : ℝ => -v * log u - w * log (r-u))
      (-v / x + w / (r-x)) x := by
  have h := ((Real.hasDerivAt_log hx.ne').const_mul (-v)).sub
    ((((hasDerivAt_id' x).const_sub r).log (sub_pos.mpr hr).ne').const_mul w)
  convert h using 1
  ring

theorem curvature {x r : ℝ} (hx : 0 < x) (hr : x < r) (v w : ℝ) :
    HasDerivAt (fun u : ℝ => -v / u + w / (r-u))
      (v / x^2 + w / (r-x)^2) x := by
  have h := ((hasDerivAt_const x (-v)).div (hasDerivAt_id' x) hx.ne').add
    ((hasDerivAt_const x w).div ((hasDerivAt_id' x).const_sub r) (sub_pos.mpr hr).ne')
  convert h using 1
  ring

theorem lower {x y r v w T : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hy1 : y ≤ 1) (ht : 0 ≤ T)
    (hv : T*y ≤ v) (hw : 0 ≤ w) :
    T ≤ v / x^2 + w / (r-x)^2 := by
  refine le_add_of_le_of_nonneg ?_ (div_nonneg hw (sq_nonneg _))
  rw [le_div_iff₀ (by positivity : 0 < x^2)]
  exact (mul_le_mul_of_nonneg_left (by nlinarith : x^2 ≤ y) ht).trans hv

/-- If the product character detects a kernel element, the sum is zero. -/
theorem vanish {G : Type*} [Group G] [Fintype G] (χ ψ : G →* ℂ)
    (f : G → ℂ) (g : G) (hf : ∀ c, f (g*c) = f c)
    (h : χ g * ψ g ≠ 1) :
    ∑ c : G, χ c * ψ c * f c = 0 := by
  have e : χ g * ψ g * (∑ c : G, χ c * ψ c * f c) =
      ∑ c : G, χ c * ψ c * f c := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun c => ?_
    change _ = χ (g*c) * ψ (g*c) * f (g*c)
    rw [map_mul, map_mul, hf]
    ring
  exact (mul_eq_zero.mp (show (χ g * ψ g - 1) *
      (∑ c : G, χ c * ψ c * f c) = 0 by rw [sub_mul, one_mul, e, sub_self])).resolve_left
        (sub_ne_zero.mpr h)

end BOC.ArcWings

#print axioms BOC.ArcWings.slope
#print axioms BOC.ArcWings.curvature
#print axioms BOC.ArcWings.lower
#print axioms BOC.ArcWings.vanish
