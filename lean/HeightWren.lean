import Mathlib

namespace BOC.HeightWren

open Finset

theorem phase (p d a h z m : ℝ) (hp : p ≠ 0) (hd : d ≠ 0)
    (he : m = h*d-a*p) : z*h/p = z*a/d + z*m/(d*p) := by
  rw [he]
  field_simp
  ring

theorem separation (a b c d p h : ℤ) :
    p*(a*d-c*b) = b*(h*d-c*p)-d*(h*b-a*p) := by ring

theorem unique (x p M : ℤ) (hp : 0 < p) (hm : M < p)
    (h : |p*x| ≤ M) : x = 0 := by
  rw [abs_mul, abs_of_pos hp] at h
  by_contra hx
  have hl : (1:ℤ) ≤ |x| := by have := abs_pos.mpr hx; omega
  nlinarith

theorem samples (n x r : ℝ) (hx : x = n/2-2*r) (hr : 0 ≤ r)
    (hn : 12*r ≤ n) :
    min (n+r) n - max x (n-x) = x ∧
    min (n+r) (n/2) - max x ((n-x)/2) = 2*r := by
  rw [min_eq_right (by linarith : n ≤ n+r), max_eq_right (by linarith : x ≤ n-x),
    min_eq_right (by linarith : n/2 ≤ n+r), max_eq_left (by linarith : (n-x)/2 ≤ x)]
  constructor <;> linarith

theorem rangeBound (n x r u v : ℝ) (hx : x = n/2-2*r)
    (hn : 12*r < n) (hr : 0 ≤ r) (hu : x ≤ u) (hv : 0 ≤ v) (hw : v ≤ x) :
    0 < n-v ∧ n-v < 3*u := by constructor <;> linarith

theorem divide (a b c d : ℝ) :
    (a-b)/d - (a-c)/d = (c-b)/d := by ring

theorem cost (M Q C : ℝ) (hM : 0 < M)
    (h : Q^3 ≤ C*M) : Q^3/M ≤ C := (div_le_iff₀ hM).mpr h

theorem residual {ι : Type} (s : Finset ι) (f w : ι → ℂ) :
    (∑ i ∈ s, f i) - (∑ i ∈ s, w i*f i) = ∑ i ∈ s, (1-w i)*f i := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem enough (J D E : ℝ) (h : D ≥ -(1/2304))
    (he : |E| ≤ 1/2304) (hj : J = D + E) :
    -(1/1152) ≤ J := by linarith [(abs_le.mp he).1]

#print axioms phase
#print axioms separation
#print axioms unique
#print axioms samples
#print axioms rangeBound
#print axioms divide
#print axioms cost
#print axioms residual
#print axioms enough

end BOC.HeightWren
