import Mathlib

namespace BOC.HeightRobin
open Finset

theorem meet (n s x y x' d d' : ℤ) (i j : ℤ)
    (h : x+y=n-i*s+d) (h' : x'+y=n-j*s+d') :
    x-x'-(j-i)*s = d-d' := by linarith

theorem separated (x x' s D d d' k : ℤ) (hd : |d| ≤ D) (he : |d'| ≤ D)
    (h : 2*D < |x-x'-k*s|) : x-x'-k*s ≠ d-d' := by
  intro e
  rw [e] at h
  have b : |d-d'| ≤ |d| + |d'| := abs_sub _ _
  omega

theorem sameLine (x x' y v : ℤ) (h : x+y=v) (h' : x'+y=v) : x=x' := by omega

theorem column (p : ℕ) (h : p ≤ 1) (pos : Bool) :
    (if pos then 1+p else 2-p) + (if pos then 1-p else p) = 2 := by
  cases pos <;> simp <;> omega

theorem localCount (rank bad : ℝ) :
    rank-bad + (1/2)*bad = rank - bad/2 := by ring

theorem marks (rp rn ap an u : ℝ) :
    (rp*(1-u)+rn*u)-(rp-ap+an) =
    (ap-rp*u)-(an-rn*u) := by ring

theorem cancel (a b c d t : ℝ) :
    (a-t*b)-(c-t*d) = (a-c)-t*(b-d) := by ring

theorem summation (s : Finset ℕ) (a b w : ℕ → ℝ) (u : ℝ) :
    ∑ i ∈ s, w i * (a i-u*b i) =
      (∑ i ∈ s, w i * a i) - u * ∑ i ∈ s, w i * b i := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem scale (H a u b : ℝ) (h : 0 < H) :
    H^2 * (a-u/H*b) = H^2*a-u*H*b := by
  field_simp

theorem transfer (M M₀ c r h e : ℝ)
    (ht : |r-4*h^2*(M₀-M)| ≤ e)
    (hb : 4*h^2*(M-M₀) ≤ c) :
    -(c+e) ≤ r := by
  linarith [(abs_le.mp ht).1]

#print axioms meet
#print axioms separated
#print axioms sameLine
#print axioms column
#print axioms localCount
#print axioms marks
#print axioms cancel
#print axioms summation
#print axioms scale
#print axioms transfer

end BOC.HeightRobin
