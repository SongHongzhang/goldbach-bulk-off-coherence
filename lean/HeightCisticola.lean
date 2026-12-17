import Mathlib

namespace BOC.HeightCisticola

def gain (k b s : ℤ) := max 0 (k-b-s)

theorem one (k a b s : ℤ) (hb : 0 ≤ b) (lo : k-a ≤ s) (hi : s ≤ k+a) :
    gain k b s + gain k b (2*k-s) ≤ max 0 (a-b) := by
  unfold gain
  omega

theorem total {ι : Type} (I : Finset ι) (k a b : ℤ) (s : ι → ℤ)
    (hb : 0 ≤ b) (lo : ∀ i ∈ I, k-a ≤ s i) (hi : ∀ i ∈ I, s i ≤ k+a) :
    (∑ i ∈ I, gain k b (s i)) + (∑ i ∈ I, gain k b (2*k-s i)) ≤
    (I.card:ℤ)*max 0 (a-b) := by
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun i h => one k a b (s i) hb (lo i h) (hi i h))).trans
    (by simp)

theorem replaceOne (k b s t : ℤ) (ht : t ≤ k-b) :
    t-s ≤ gain k b s := by unfold gain; omega

theorem combine (b e x y u : ℝ) (h : b ≤ e+x) (g : b ≤ e+y)
    (a : x+y ≤ u) : 2*(b-e) ≤ u := by linarith

theorem sharp (b e r g : ℝ) (hg : 0 < g) (h : 2*(b-e) ≤ r*g) :
    2*(b-e)/g ≤ r := (div_le_iff₀ hg).mpr h

#print axioms one
#print axioms total
#print axioms replaceOne
#print axioms combine
#print axioms sharp

end BOC.HeightCisticola
