import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BOC.HeightHankel

theorem traceStep (p s a b : ℤ) :
    (p*a-s)-(p*b-s) = p*(a-b) := by ring

theorem blockCongruence {ι : Type} (p : ℤ) (c : ι → ℤ) (o : ι) :
    (∀ i, p ∣ c o - c i) ↔ ∀ i j, p ∣ c i - c j := by
  constructor
  · intro h i j
    have hh := dvd_sub (h j) (h i)
    rwa [show c o-c j-(c o-c i)=c i-c j by ring] at hh
  · intro h i
    exact h o i

theorem translateSum {ι : Type} (s : Finset ι) (a b : ι → ℤ) (k : ℤ)
    (ha : ∑ i ∈ s, a i = 0) :
    (∑ i ∈ s, (b i-k)*a i) = ∑ i ∈ s, b i*a i := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, mul_zero, sub_zero]

theorem commonDimension (L d k g : ℤ) :
    (L-d)+(L-k)-(L-d-k+g) = L-g := by ring

theorem gramStep (x a b : ℝ) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    (x*a)/(x*b) = a/b := by field_simp

theorem discriminantCost (t u a b e : ℝ)
    (h : t ≤ 2*u*a+u*b) (he : 2*u ≤ e) (ha : 0 ≤ a) :
    t-e*a ≤ u*b := by nlinarith

theorem jetGain (H m s : ℝ) :
    ((m+s)^2-m^2)*H/2 = m*s*H+s^2*H/2 := by ring

theorem absorb (u s H : ℝ) (h : u ≤ s*H/8) (hs : 0 ≤ s) :
    s*u ≤ s^2*H/8 := by nlinarith [mul_le_mul_of_nonneg_left h hs]

theorem dualVolume (lower upper d R : ℝ)
    (hd : 0 < d) (hr : 0 < R)
    (hl : -(d*R)/2 ≤ lower) (hu : upper ≤ -(d*R)) : upper < lower := by
  linarith [mul_pos hd hr]

theorem roundRow (r x z a : ℝ) (h : x=z+r*a) (k : ℤ) :
    z+(k:ℝ)*a-x=((k:ℝ)-r)*a := by rw [h]; ring

#print axioms traceStep
#print axioms blockCongruence
#print axioms translateSum
#print axioms commonDimension
#print axioms gramStep
#print axioms discriminantCost
#print axioms jetGain
#print axioms absorb
#print axioms dualVolume
#print axioms roundRow

end BOC.HeightHankel
