import Mathlib
namespace BOC.HeightChough
open Finset

theorem equalMass {ι : Type*} (s t : Finset ι) (h : s.card = t.card) (c : ℤ) :
    (∑ _i ∈ s, c) - (∑ _i ∈ t, c) = 0 := by simp [h]

theorem half (x n p : ℝ) (hx : 0 < x) (hn : n ≤ 1.01*x)
    (h : 0.51*x ≤ p) (u : p ≤ 0.95*x) (l : x ≤ n) :
    n < 2*p ∧ x/20 ≤ n-p := by constructor <;> linarith

theorem shift (x n p s a : ℝ) (v : n-p ≥ x/20) (h : s ≤ x/100)
    (g : -x/100 ≤ a) : 3*x/100 ≤ n-s+a-p := by linarith

theorem interval (x n : ℝ) (hx : 0 < x) (hn : n ≤ 1.01*x) (c : ℝ)
    (hc : 0.69 ≤ c) : 0.44*x*c > 0.30*n := by nlinarith

theorem margin (x t u : ℝ) (ht : t ≤ 1.01*x) (hu : 0.29*x ≤ u) :
    t-4*u ≤ -0.15*x := by linarith

theorem rows (t a b : ℤ) :
    (t-4*a)-(t-4*b)=4*(b-a) := by ring

theorem roots (b q n v r l : ℤ) (e : q*l=n-v+b*r) :
    q*(v-b*r)-(-b*q)*r=q*v ∧ q*l-b*r=n-v ∧
    (-b*q)*l-b*(v-b*r)= -b*n := by
  refine ⟨by ring, by linarith, ?_⟩
  linear_combination -b*e

theorem residue (b q n v r l j : ℤ) (e : q*l=n-v+b*r) :
    n-v+b*(r+q*j)=q*(l+b*j) := by linear_combination -e

theorem compare (g t u e a : ℝ) (h : t-u ≥ g+2*e) (hu : |a-u| ≤ e)
    (he : 0 < e) : t-a > g := by linarith [le_abs_self (a-u)]

#print axioms equalMass
#print axioms half
#print axioms shift
#print axioms interval
#print axioms margin
#print axioms rows
#print axioms roots
#print axioms residue
#print axioms compare
end BOC.HeightChough
