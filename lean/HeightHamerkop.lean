import Mathlib

namespace BOC.HeightHamerkop
open Finset

theorem dual (n r g j w : ℤ) (h : g ≤ w-4*(n-r))
    (he : j=g+n-2*r) : j ≤ w-(n+2*(n-r)) := by omega

theorem shift (c a e b j : ℤ) (h : c ≤ j+a+b) (hg : j ≤ e) (he : 0 ≤ e) :
    max (c-a-b) 0 ≤ e := by omega

theorem minCap (d e u v : ℤ) (h : d ≤ e+u) (g : d ≤ e+v) :
    d ≤ e+min u v := by omega

theorem matchSlots (p q a c : ℤ) (h : 2*(a+c) < q-p) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : max (c-a) 0 ≤ q-c-(p-a) := by omega

theorem fromBoth (s : Finset ℕ) (d e k : ℕ → ℤ)
    (h : ∀ i ∈ s, d i ≤ e i + k i) :
    ∑ i ∈ s, d i ≤ (∑ i ∈ s, e i) + ∑ i ∈ s, k i := by
  rw [← sum_add_distrib]
  exact sum_le_sum h

theorem recordBound (d v k g b a t : ℝ)
    (h : d-v/2 ≤ a-g+t) (hp : a-b-t ≤ d-2*k)
    (hs : v ≤ 4*k+4*t) : g-b ≤ 4*t := by linarith

theorem floorMass (d v k e g b a t : ℝ)
    (h : d-v/2 ≤ a-g+t) (hp : a-b-t ≤ d-2*e)
    (hs : v ≤ 4*e+4*k+t) : g-b-3*t ≤ 2*k ∨ t < 0 := by
  by_cases ht : t < 0
  · exact Or.inr ht
  exact Or.inl (by linarith)

#print axioms dual
#print axioms shift
#print axioms minCap
#print axioms matchSlots
#print axioms fromBoth
#print axioms recordBound
#print axioms floorMass

end BOC.HeightHamerkop
