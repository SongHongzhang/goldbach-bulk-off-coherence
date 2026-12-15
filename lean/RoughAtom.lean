import Mathlib

namespace BOC.RoughAtom
open Finset

def joint (t z a b c d : ℝ) : ℝ :=
  (1-2*t+z)*a*c + (t-z)*b*c + (t-z)*a*d + z*b*d

theorem localDiff (t z a b c d : ℝ) :
    joint t z a b c d - ((1-t)*a+t*b)*((1-t)*c+t*d) =
    (z-t^2)*(b-a)*(d-c) := by
  unfold joint
  ring

theorem single (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1) :
    |t-t^2| ≤ t := by
  rw [abs_of_nonneg (by nlinarith : 0 ≤ t-t^2)]
  exact sub_le_self _ (sq_nonneg _)

theorem disjointCase (t : ℝ) : |0-t^2| = t^2 := by
  rw [zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]

theorem lift {b c : ℝ} (h : b = 1 ∨ b = -1) (a : ℝ)
    (ha : b = 1 → a = c) (hb : b = -1 → a = 0) :
    c*b = 2*a-c := by
  rcases h with h|h
  · rw [ha h,h]; ring
  · rw [hb h,h]; ring

theorem oddLoss (c : ℝ) : |c - (2*0-c)| = 2*|c| := by
  rw [show c-(2*0-c)=2*c by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem adjust (x y t : ℝ) (hy : y ≠ 0) : x + (t-x)/y*y = t := by
  rw [div_mul_cancel₀ _ hy]; ring

theorem affine {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (u : ℝ) :
    ∑ i ∈ s, (f i + u*g i) =
    (∑ i ∈ s, f i) + u * ∑ i ∈ s, g i := by
  rw [sum_add_distrib, mul_sum]

theorem compare (s a b c : ℝ) :
    s*(a-c)^2 - s*(b-c)^2 = s*(a-b)*(a+b-2*c) := by ring

theorem threePrimes (a b c d : ℝ) :
    1 - (1-(1-d)*a) - (1-(1-d)*b) - (1-(1-d)*c) +
    (1-(1-d)*(a+b)) + (1-(1-d)*(a+c)) = -(1-d)*a := by ring

theorem crosses (e I : ℝ) (h : 0 < e) (h' : e < 2)
    (lo : 7/4 < e) (hi : 1/8 < I) :
    0 < 4/e - 2 ∧ 4/e-2-4/e*I < 0 := by
  constructor
  · field_simp; linarith
  · field_simp; linarith

end BOC.RoughAtom
#print axioms BOC.RoughAtom.localDiff
#print axioms BOC.RoughAtom.single
#print axioms BOC.RoughAtom.disjointCase
#print axioms BOC.RoughAtom.lift
#print axioms BOC.RoughAtom.oddLoss
#print axioms BOC.RoughAtom.adjust
#print axioms BOC.RoughAtom.affine
#print axioms BOC.RoughAtom.compare
#print axioms BOC.RoughAtom.threePrimes
#print axioms BOC.RoughAtom.crosses
