import Mathlib

namespace BOC.HeightLark

open Finset

theorem pairCoeff (n h a : ℚ) :
    let b := fun t : ℚ => t*(t-1)/2
    2*b (-h*n) - b (-h*(n+a)) - b (-h*(n-a)) = -h^2*a^2 := by
  dsimp
  ring

theorem allPairs {ι : Type*} (s : Finset ι) (a : ι → ℚ) (n h : ℚ) :
    let b := fun t : ℚ => t*(t-1)/2
    ∑ i ∈ s, (2*b (-h*n) - b (-h*(n+a i)) - b (-h*(n-a i))) =
      -(h^2) * ∑ i ∈ s, (a i)^2 := by
  dsimp
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => pairCoeff n h (a i)

theorem shiftDiff (u v : ℤ) :
    (v+1-(u+1)) * (-v- -u) = -(v-u)^2 := by ring

theorem positiveLead {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hs : s.Nonempty) (hw : ∀ i ∈ s, w i ≠ 0) :
    0 < ∑ i ∈ s, (w i)^2 := by
  exact sum_pos (fun i hi => sq_pos_of_ne_zero (hw i hi)) hs

theorem clearSquare {ι : Type*} (s : Finset ι) (w : ι → ℚ) (d : ℚ) :
    d^2 * ∑ i ∈ s, (w i)^2 = ∑ i ∈ s, (d * w i)^2 := by
  simp only [mul_pow, mul_sum]

theorem firstResidue {K ι : Type*} [Field K] (s : Finset ι) (w : ι → K)
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ∑ i ∈ s, w i ≠ 0) : ∑ i ∈ s, a * w i * b * c ≠ 0 := by
  rw [← sum_mul, ← sum_mul, ← mul_sum]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha h) hb) hc

theorem orderStep (r : ℤ) : (r+1)*r + 2*(r+1) - (r*(r-1)+2*r) =
    2*(r+1) := by ring

theorem denominatorDegree (r : ℤ) :
    2*(r*(r-1)) + 2*r = 2*r^2 := by ring

theorem rationalNeighbour (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a*d + b*d = c*b) :
    (a : ℚ)/b + 1 = (c : ℚ)/d := by
  have ht : (a : ℚ)*d + b*d = (c : ℚ)*b := by exact_mod_cast h
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  field_simp
  linarith

#print axioms pairCoeff
#print axioms allPairs
#print axioms shiftDiff
#print axioms positiveLead
#print axioms clearSquare
#print axioms firstResidue
#print axioms orderStep
#print axioms denominatorDegree
#print axioms rationalNeighbour

end BOC.HeightLark
