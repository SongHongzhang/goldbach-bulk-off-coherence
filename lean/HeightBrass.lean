import Mathlib

namespace BOC.HeightBrass

open Finset

theorem marked {R : Type*} [CommRing R] (a b j k r : R) :
    (r-(j+k))*(a*b) = r*(a*b)-(j*a)*b-a*(k*b) := by ring

theorem zeroClass (j r : ℕ) (hr : 0 < r) (hj : 0 < j) (hd : r ∣ j) :
    1 - (j : ℝ)/r ≤ 0 := by
  rw [sub_nonpos,le_div_iff₀ (by positivity : 0 < (r : ℝ)),one_mul]
  exact_mod_cast Nat.le_of_dvd hj hd

theorem cost (j r : ℕ) (hr : 0 < r) :
    (j : ℝ)/r-1 ≤ (j : ℝ) := by
  have e : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < (r : ℝ))]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem geometric (j : ℕ) : (j : ℝ) ≤ 8 * (9/8:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 9/8 by norm_num) (n := j)]

theorem oneSided (f c a b δ : ℝ) (hc : c = f-a+b)
    (ha : 0 ≤ a) (hb : b ≤ δ) : c ≤ f + δ := by linarith

theorem detSign (s b D c f : ℝ) (hs : 0 ≤ s) (hu : s ≤ 2*b)
    (hD : 4096 ≤ D) (hr : |2*b-D*c| ≤ 1) (hc : c ≤ f + 1/24000) :
    -1/3000 < f := by
  by_contra! h
  have hneg : c ≤ -7/24000 := by linarith
  nlinarith [(abs_le.mp hr).2]

theorem combine (a b c : ℝ) (m n : ℕ) :
    a^m * b * (a^n * c) = a^(m+n) * (b*c) := by
  rw [pow_add]
  ring

#print axioms marked
#print axioms zeroClass
#print axioms cost
#print axioms geometric
#print axioms oneSided
#print axioms detSign
#print axioms combine

end BOC.HeightBrass
