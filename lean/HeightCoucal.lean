import Mathlib
namespace BOC.HeightCoucal
open Finset

theorem offDiag (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ s, ∑ q ∈ s, if q = p then (0:ℝ) else f p) =
      ((s.card : ℝ)-1)*∑ p ∈ s, f p := by
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have e : ∑ q ∈ s, (if q=p then (0:ℝ) else f p) =
      ∑ q ∈ s, (f p - if q=p then f p else 0) := by
    refine sum_congr rfl fun q _ => ?_
    split <;> simp
  rw [e, sum_sub_distrib]
  simp [hp, sub_mul]

theorem reconstruct (k s t : ℝ) (h : 1 ≤ k) :
    (1-k)*(s+t)+(k-1)*s+max (k-1) 0*t = 0 := by
  rw [max_eq_left (sub_nonneg.mpr h)]
  ring

theorem empty (t : ℝ) :
    (1-(0:ℝ))*(0+t)+(0-1)*0+max ((0:ℝ)-1) 0*t=t := by norm_num

theorem pairCount (k t : ℝ) (h : 1 ≤ k) :
    k*(k-1)/2 * (2*t/k) = max (k-1) 0*t := by
  rw [max_eq_left (sub_nonneg.mpr h)]
  have p : 0 < k := by linarith
  field_simp

theorem triple (a b c : ℝ) :
    (a+b)+(a+c)+(b+c)=2*(a+b+c) := by ring

theorem mixed (a b c : ℝ) :
    (a+b)+max ((2:ℝ)-1) 0*c = a+b+c := by norm_num

theorem singleton (a : ℝ) :
    max ((1:ℝ)-1) 0*a = 0 := by norm_num

theorem recover (C L R S A B : ℝ) (u : C=R+A) (w : L=S+B) :
    C-L=(A-B)+(R-S) := by linarith

theorem direction (x y z w : ℝ) (h : x = y+z) (e : z ≥ w-y) : x ≥ w := by linarith

#print axioms offDiag
#print axioms reconstruct
#print axioms empty
#print axioms pairCount
#print axioms triple
#print axioms mixed
#print axioms singleton
#print axioms recover
#print axioms direction
end BOC.HeightCoucal
