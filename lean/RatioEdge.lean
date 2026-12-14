import Mathlib

noncomputable section
namespace BOC.RatioEdge

open Finset

theorem relative {p z : ℝ} (hp : 2 < p) (hz : 0 ≤ z) :
    ((1 - z / (p-1)^2) / (1 - 1 / (p-1)^2)) / (1+(z-1)/p) =
    1 + (1-z)/((p-2)*(1+z/(p-1))) := by
  have h : 0 < p-1 := by linarith
  have h2 : 0 < p-2 := by linarith
  have h3 : 0 < p := by linarith
  have h4 : 0 < (p-1)^2 - 1 := by nlinarith
  have h5 : 0 < p+(z-1) := by linarith
  have h6 : 0 < p-1+z := by linarith
  have h7 : 0 < 1 - 1 / (p-1)^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have h8 : 0 < 1+(z-1)/p := by
    have hh : (-1 : ℝ) < (z-1)/p := by rw [lt_div_iff₀ h3]; linarith
    linarith
  field_simp
  ring

theorem defect {ι : Type*} (s : Finset ι) (u : ι → ℝ) (f : ℝ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hzero : f 0 = 0)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |f (a+b)-f a-f b| ≤ 2*a*b) :
    |f (∑ i ∈ s, u i) - ∑ i ∈ s, f (u i)| ≤
      (∑ i ∈ s, u i)^2 - ∑ i ∈ s, (u i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    have hm := h (u i) (∑ j ∈ s, u j) (hu i) (sum_nonneg fun j _ => hu j)
    rw [abs_le] at hm ih ⊢
    constructor <;> linarith [hm.1, hm.2, ih.1, ih.2]

theorem repeated (f : ℝ → ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |f (a+b)-f a-f b| ≤ 2*a*b)
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    |f (((k:ℝ)+1)*x) - f ((k:ℝ)*x) - f x| ≤ 2*k*x^2 := by
  simpa only [add_mul, one_mul, ← mul_assoc, sq] using h ((k:ℝ)*x) x (by positivity) hx

theorem split {p : ℝ} (hp : 2 < p) :
    (p-1)/(p*(p-2)) = 1/p+1/(p*(p-2)) := by
  have h : 0 < p-2 := by linarith
  have h' : 0 < p := by linarith
  field_simp
  ring

theorem gap {N d s : ℝ} (hN : d ≤ N) (hd : 0 ≤ d) (hs : s ≤ Real.log (1+d)) :
    0 ≤ N + d - 2*s := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+d by positivity)]

theorem strictGap {N d s : ℝ} (hN : d ≤ N) (hn : 0 < N) (hd : 0 ≤ d)
    (hs : s ≤ Real.log (1+d)) :
    0 < N + d - 2*s := by
  rcases hd.eq_or_lt with h|h
  · subst d
    simp only [add_zero, Real.log_one] at hs
    linarith
  · linarith [Real.log_lt_sub_one_of_pos (show 0 < 1+d by positivity)
      (by linarith)]

end BOC.RatioEdge
#print axioms BOC.RatioEdge.relative
#print axioms BOC.RatioEdge.defect
#print axioms BOC.RatioEdge.repeated
#print axioms BOC.RatioEdge.split
#print axioms BOC.RatioEdge.gap
#print axioms BOC.RatioEdge.strictGap
