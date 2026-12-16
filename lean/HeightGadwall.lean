import Mathlib

namespace BOC.HeightGadwall

open Finset

theorem gridPreimage (s w : Finset ℕ) :
    (s.image₂ (fun m k => m+k) w).card ≤ s.card*w.card := by
  exact card_image₂_le (fun m k : ℕ => m+k) s w

theorem denominator (p h : ℝ) (hh : 0 < h) (hp : h/4 ≤ p) :
    1/p ≤ 4/h := by
  have h0 : 0 < p := by linarith
  rw [div_le_div_iff₀ h0 hh]
  linarith

theorem stableClass (q n m : ℕ) (h : q ∣ m) : q ∣ n+m ↔ q ∣ n :=
  Nat.dvd_add_left h

theorem simultaneousHit (f u v : ℕ) (hu : f ∣ u) (hv : f ∣ v) :
    f ∣ u-v := Nat.dvd_sub hu hv

theorem difference (a b x y t : ℝ) :
    a*x-b*y-(a-b)*t = (a-b)*(x-t)+b*(x-y) := by ring

theorem localAverage (p c s : ℝ)
    (h : s = c*(-1)) : s/(p-2) = c*(-1/(p-2)) := by
  rw [h, mul_div_assoc]

theorem cost (a b t u : ℝ) (h : |a-b| ≤ u) :
    max (a-t) 0 ≤ max (b-t) 0 + u := by
  have h1 := (abs_le.mp h).2
  have h2 := (abs_nonneg (a-b)).trans h
  exact max_le (by linarith [le_max_left (b-t) (0:ℝ)])
    (by linarith [le_max_right (b-t) (0:ℝ)])

theorem correction (s a c q d : ℝ) (h : c = s*(a+q+d)) :
    c-s*a = s*q+s*d := by rw [h]; ring

#print axioms gridPreimage
#print axioms denominator
#print axioms stableClass
#print axioms simultaneousHit
#print axioms difference
#print axioms localAverage
#print axioms cost
#print axioms correction

end BOC.HeightGadwall
