import Mathlib

open Finset

namespace BOC.ArcException

/-- Cost of omitting the indicated terms of a weighted average. -/
theorem omitTerms {ι : Type*} (S : Finset ι) (bad : ι → Prop) [DecidablePred bad]
    (w D : ι → ℝ) {H : ℝ} (hd : ∀ i ∈ S, |D i| ≤ H)
    (hw : ∀ i ∈ S, |w i| ≤ 2) :
    |(∑ i ∈ S, w i * D i) - ∑ i ∈ S with ¬bad i, w i * D i| ≤
      ((S.filter bad).card : ℝ) * (2 * H) := by
  have h := sum_filter_add_sum_filter_not S bad (fun i => w i * D i)
  rw [← h, add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  have hs := (mem_filter.mp hi).1
  rw [abs_mul]
  exact mul_le_mul (hw i hs) (hd i hs) (abs_nonneg _) (by norm_num)

/-- A conductor below a first threshold can only meet conductors below
    the second threshold, provided their quotient after reduction is small. -/
theorem nearby {d e X Y : ℕ} (hd : 0 < d) (hd' : d ≤ Y)
    (h : e / d.gcd e ≤ X) : e ≤ Y * X := by
  calc
    e = d.gcd e * (e / d.gcd e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
    _ ≤ Y * X := Nat.mul_le_mul ((Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)).trans hd') h

theorem cost {h L R M : ℝ} (hh : 0 < h) (hl : 0 < L) (hr : 0 < R)
    (hc : M ≤ 1 + L / R) :
    M * (2*h) / L ≤ 2*h / L + 2*h / R := by
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*h by positivity)) hl.le).trans
  apply le_of_eq
  field_simp

theorem center {gauss r f g phi t : ℂ} (ht : gauss ^ 2 = t) :
    (gauss / phi * r * f) * (gauss / phi * r * g) =
      t / phi ^ 2 * r ^ 2 * (f*g) := by
  rw [← ht]
  ring

end BOC.ArcException

#print axioms BOC.ArcException.omitTerms
#print axioms BOC.ArcException.nearby
#print axioms BOC.ArcException.cost
#print axioms BOC.ArcException.center
