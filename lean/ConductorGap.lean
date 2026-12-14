import Mathlib

open Finset Real
noncomputable section
namespace BOC.ConductorGap

/-- Among card(s)+1 adjacent half-open intervals there is an empty interval.
The selected upper endpoint is included. -/
theorem gap (s : Finset ℝ) (a w : ℝ) (hw : 0 < w) :
    ∃ q, a+w ≤ q ∧ q ≤ a+(s.card+1:ℝ)*w ∧ ∀ y ∈ s, y ≤ q → y ≤ q-w := by
  by_contra! h
  have bad : ∀ i ∈ range (s.card+1), ∃ y ∈ s,
      a+i*w < y ∧ y ≤ a+(i+1:ℝ)*w := by
    intro i hi
    have hl : 0 ≤ (i:ℝ) := by positivity
    have hu : (i:ℝ) ≤ s.card := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨y,hy,hy₁,hy₂⟩ := h (a+(i+1:ℝ)*w)
      (by nlinarith) (by nlinarith)
    exact ⟨y,hy,by linarith,hy₁⟩
  choose! f hf using bad
  have hl : ∀ i ∈ range (s.card+1), ∀ j ∈ range (s.card+1), i < j → f i < f j := by
    intro i hi j hj hij
    have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    exact ((hf i hi).2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      h₁ hw.le) a)).trans_lt (hf j hj).2.1
  have hcard : (range (s.card+1)).card ≤ s.card := by
    apply card_le_card_of_injOn f (fun i hi => (hf i hi).1)
    intro i hi j hj he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact ((hl i hi j hj hh).ne he).elim
    · exact hh
    · exact ((hl j hj i hi hh).ne he.symm).elim
  rw [card_range] at hcard
  omega

/-- All variables d, f, l, q are logarithms in this estimate.
Either the common multiple is far below the cutoff, or the ratio
sqrt(df)/lcm(d,f) in the original variables is small. -/
theorem pair {h q d f l B R : ℝ}
    (hh : 1 ≤ h) (hd : d ≤ q - 2*h^2) (hf : f ≤ q - 2*h^2) (hr : 0 ≤ R)
    (whole : B ≤ R * exp ((d+f)/2-l))
    (tail : l ≤ q → B ≤ R * exp (-(q-l)/h)) :
    B ≤ R * exp (-h) := by
  by_cases h₀ : l ≤ q-h^2
  · apply (tail (by nlinarith)).trans
    apply mul_le_mul_of_nonneg_left _ hr
    rw [exp_le_exp, div_le_iff₀ (by linarith : 0 < h)]
    nlinarith
  · apply whole.trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hr

/-- Sum a uniform pair error against an arbitrary finite table of weights. -/
theorem total {ι : Type*} (s : Finset ι) (v : ι → ℝ) (E : ι → ι → ℂ)
    {B : ℝ} (hb : ∀ i ∈ s, ∀ j ∈ s, ‖E i j‖ ≤ B * v i * v j) :
    ‖∑ i ∈ s, ∑ j ∈ s, E i j‖ ≤ B * (∑ i ∈ s, v i)^2 := by
  rw [sq, ← mul_assoc, mul_sum s v B, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => by
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j hj => hb i hi j hj))

end BOC.ConductorGap

#print axioms BOC.ConductorGap.gap
#print axioms BOC.ConductorGap.pair
#print axioms BOC.ConductorGap.total
