import Mathlib

namespace BOC.BitSmith

theorem mobius {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℤ) :
    (∑ t ∈ s.powerset, (-1:ℤ)^t.card * ∏ i ∈ t, (1 - 2*x i)) =
    2^s.card * ∏ i ∈ s, x i := by
  simpa [show ∀ i, 1 - (1 - 2*x i) = 2*x i from fun _ => by ring,
    Finset.prod_mul_distrib] using
    (Finset.prod_sub (fun _ => (1:ℤ)) (fun i => 1 - 2*x i) s).symm

theorem quartic (x : ℝ) :
    4*x - 6*x^2 + 4*x^3 - x^4 = 1 - (1-x)^4 := by ring

theorem loss {x t : ℝ} (hx : |1-x| ≤ t) :
    0 ≤ 1-(4*x-6*x^2+4*x^3-x^4) ∧ 1-(4*x-6*x^2+4*x^3-x^4) ≤ t^4 := by
  rw [quartic, sub_sub_cancel]
  exact ⟨by positivity, by simpa [← abs_pow, abs_of_nonneg (show 0 ≤ (1-x)^4 by positivity)] using pow_le_pow_left₀ (abs_nonneg _) hx 4⟩

theorem uniform {ι : Type*} (s : Finset ι) (b : ι → ℝ) (u : Finset ι) (t : ℝ)
    (h : ∀ i ∈ s, b i ≤ 1) (h' : ∀ i ∈ s, i ∉ u → b i ≤ t^4) :
    ∑ i ∈ s, b i ≤ s.card * t^4 + u.card := by
  classical
  calc
    _ ≤ ∑ i ∈ s, (t^4 + if i ∈ u then (1:ℝ) else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      split_ifs with hmem
      · exact (h i hi).trans (by simp [show 0 ≤ t^4 by positivity])
      · simpa using h' i hi hmem
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
      apply add_le_add_right
      exact_mod_cast Finset.card_le_card (show s.filter (fun i => i ∈ u) ⊆ u by intro i hi; exact (Finset.mem_filter.mp hi).2)

theorem orient (m r n : ℤ) : (2*m-r)-(2*m-n) = n-r := by ring

theorem transfer {a b r s e : ℝ}
    (ha : 0 ≤ r-a) (ha' : r-a ≤ e) (hb : 0 ≤ s-b) (hb' : s-b ≤ e) :
    |a-b-(r-s)| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms mobius
#print axioms quartic
#print axioms loss
#print axioms uniform
#print axioms orient
#print axioms transfer
end BOC.BitSmith
