import Mathlib

namespace BOC.HeightPhasor

open Finset

theorem cutoff (x t : ℝ) (ht : 0 < t) (hx : 10*t^2 ≤ x) :
    Real.exp (-x/t) ≤ Real.exp (-5*t) * Real.exp (-x/(2*t)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  linarith

theorem localSeries (p x z : ℂ) (hp : p ≠ 2) (h : x*z ≠ 1) :
    1 + 2*((p-1)/(p-2))*(x*z/(1-x*z)) =
      (p-2+p*x*z)/((p-2)*(1-x*z)) := by
  have h₁ := sub_ne_zero.mpr hp
  have h₂ := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

theorem logRatio (A B R T : ℝ) (ha : 0 < A) (hb : 0 < B) :
    R/2*(Real.log A - 2*Real.log T) - R/2*(Real.log B - 2*Real.log T) =
    R/2*Real.log (A/B) := by
  rw [Real.log_div ha.ne' hb.ne']
  ring

theorem cancel (z : ℂ) (r j : ℕ) (hr : z^r = 1) (hj : z^j ≠ 1) :
    ∑ i ∈ range r, (z^i)^j = 0 := by
  simp_rw [← pow_mul, mul_comm _ j, pow_mul]
  apply (mul_left_inj' (sub_ne_zero.mpr hj)).mp
  rw [geom_sum_mul, zero_mul, ← pow_mul, mul_comm, pow_mul, hr, one_pow, sub_self]

theorem detect {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) (b : ℝ)
    (h : ∑ i, v i < (Fintype.card ι : ℝ)*b) : ∃ i, v i < b := by
  by_contra! hn
  apply h.not_ge
  simpa using (sum_le_sum (s := univ) fun i _ => hn i)

theorem cover {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → Equiv.Perm κ) (s : Finset κ) (h : ∀ x, ∃ i, f i x ∈ s) :
    Fintype.card κ ≤ Fintype.card ι * s.card := by
  have hs : (univ : Finset κ) ⊆ univ.biUnion (fun i => s.image (f i).symm) := by
    intro x _
    obtain ⟨i,hi⟩ := h x
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨f i x,hi,by simp⟩⟩
  have h₀ := card_le_card hs
  rw [card_univ] at h₀
  refine le_trans (le_trans h₀ card_biUnion_le) ?_
  simpa using (sum_le_sum (s := (univ : Finset ι))
    (fun i _ => (card_image_le (s := s) (f := (f i).symm))))

theorem margin (f g e : ℝ) (hf : f ≤ -(1:ℝ)/3000)
    (hg : 1/2304-1/100000 ≤ g) (he : e ≤ 1/100000) :
    f-g+e < -1/1600 := by linarith

#print axioms cutoff
#print axioms localSeries
#print axioms logRatio
#print axioms cancel
#print axioms detect
#print axioms cover
#print axioms margin

end BOC.HeightPhasor
