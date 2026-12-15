import Mathlib

namespace BOC.AxisBand

open Finset

theorem cross {ι : Type*} (s : Finset ι) (w : ι → ℝ) (b t : ℝ)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (h : ∀ i ∈ s, w i ≤ b) (hs : t ≤ ∑ i ∈ s, w i) :
    ∃ u ⊆ s, t ≤ ∑ i ∈ u, w i ∧ (∑ i ∈ u, w i) ≤ t + b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, Subset.rfl, hs, by simpa using add_nonneg ht hb⟩
  | @insert a s ha ih =>
    by_cases g : t ≤ ∑ i ∈ s, w i
    · obtain ⟨u, hu, he⟩ := ih (fun i hi => h i (mem_insert_of_mem hi)) g
      exact ⟨u, hu.trans (subset_insert a s), he⟩
    · refine ⟨insert a s, Subset.rfl, hs, ?_⟩
      rw [sum_insert ha, add_comm]
      exact add_le_add (le_of_not_ge g) (h a (mem_insert_self a s))

theorem offset (m r e : ℝ)
    (hs : 1 ≤ m*r) (hb : m*r ≤ 1 + m*e) :
    |m*r-1| ≤ m*e := by
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  linarith

theorem support (x p d n t : ℕ) (hpos : 0 < x) (hx : x ≤ n) (hd : d ∣ x)
    (hp : p ∣ x) (hg : Nat.Coprime p d) (ht : t ≤ d) :
    p*t ≤ n := by
  have h := hg.mul_dvd_of_dvd_of_dvd hp hd
  exact (Nat.mul_le_mul_left p ht).trans ((Nat.le_of_dvd hpos h).trans hx)

theorem disjoint {ι : Type*} (x d : Finset ι) (k : ℕ)
    (hd : d ⊆ x) (hk : k < d.card) : ¬ x.card ≤ k :=
  not_le_of_gt (hk.trans_le (card_le_card hd))

theorem insertBand (q a s : ℝ) :
    q + 2*(-s*a) + s*a^2 = q-s + s*(a-1)^2 := by ring

theorem deleteLow (f g e : ℝ) :
    (f + g - e)^2 - (f - e)^2 = 2*f*g + g^2 - 2*e*g := by ring

theorem smallPair (q r s m e : ℝ) (hs : 0 ≤ s)
    (h : |q-s*m^2-(r-s)| ≤ e) (hm : |m| ≤ e) :
    |q-(r-s)| ≤ e + s*e^2 := by
  have hsq : m^2 ≤ e^2 := by
    rw [← sq_abs m]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [show q-(r-s)=q-s*m^2-(r-s)+s*m^2 by ring]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [abs_of_nonneg (mul_nonneg hs (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left hsq hs

end BOC.AxisBand
#print axioms BOC.AxisBand.cross
#print axioms BOC.AxisBand.offset
#print axioms BOC.AxisBand.support
#print axioms BOC.AxisBand.disjoint
#print axioms BOC.AxisBand.insertBand
#print axioms BOC.AxisBand.deleteLow
#print axioms BOC.AxisBand.smallPair
