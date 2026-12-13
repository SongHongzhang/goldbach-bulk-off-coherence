import Mathlib

namespace BOC

open Filter

/-- A bounded error can only stay large if the subtracted tail diverges. -/
theorem absorb {α : Type*} (l : Filter α) (E T D : α → ℝ) (C B : ℝ)
    (hc : 0 < C) (he : ∀ᶠ n in l, E n ≤ B)
    (ht : ∀ᶠ n in l, 0 ≤ T n)
    (hd : ∀ᶠ n in l, D n ≤ C * E n - T n)
    (hforce : ∀ δ : ℝ, 0 < δ → ∀ K : ℝ, ∀ᶠ n in l, δ ≤ E n → K ≤ T n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, D n ≤ ε := by
  intro ε hε
  filter_upwards [he, ht, hd, hforce (ε / C) (by positivity) (C * B)] with n hn tn dn fn
  by_cases h : ε / C ≤ E n
  · have := fn h
    nlinarith [mul_le_mul_of_nonneg_left hn hc.le]
  · have := (lt_div_iff₀ hc).mp (lt_of_not_ge h)
    linarith

/-- Adjoining one prime with a small individual weight cannot use up the pool. -/
theorem unused {ι : Type*} [DecidableEq ι] (s t : Finset ι) (w : ι → ℝ)
    (δ cap : ℝ) (hst : t ⊆ s) (hw : ∀ i ∈ t, w i ≤ cap)
    (hlim : (t.card:ℝ) * cap ≤ δ/2) (hpool : δ ≤ ∑ i ∈ s, w i) :
    δ/2 ≤ ∑ i ∈ s \ t, w i := by
  have bound : (∑ i ∈ t, w i) ≤ ∑ _i ∈ t, cap := Finset.sum_le_sum hw
  rw [Finset.sum_const, nsmul_eq_mul] at bound
  have he := Finset.sum_sdiff hst (f := w)
  linarith

/-- The signed quantity kept when the central main term is not completed. -/
theorem sufficient (n X Y S P M A J err η : ℝ)
    (hX : -(n/1152) + η ≤ X - Y - (S-P))
    (hm : M ≤ S + η/3) (ha : P - η/3 ≤ A)
    (he : err ≤ η/3) (hj : J = X-Y-(M-A)-err) :
    -(n/1152) ≤ J := by
  linarith

end BOC

#print axioms BOC.absorb
#print axioms BOC.unused
#print axioms BOC.sufficient
