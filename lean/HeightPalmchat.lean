import Mathlib

namespace BOC.HeightPalmchat

theorem same (k i j : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 1)
    (hj : 0 ≤ j) (hj' : j ≤ 1) (h : i=j-k) : -1 ≤ k ∧ k ≤ 1 := by omega

theorem primePrime (v h : ℝ) (hv : 0 < v) (hh : 0 < h) :
    v^4*(1/(v*h))^2=v^2/h^2 := by field_simp

theorem mixed (v h : ℝ) (hv : 0 < v) (hh : 0 < h) :
    v^4*(1/(v*h))*(1/(v*h))=v^2/h^2 := by field_simp

theorem productError (s y : ℝ) (hs : s ≤ 101/100) (hy : y ≤ 51/100) :
    7/10*s+1/4*y-17/20 ≤ -15/1000 ∧
    7/8*s+1/8*y-1 ≤ -5/100 := by constructor <;> linarith

theorem length (v h g : ℝ) (hv : 0 < v) (hh : 0 < h) (hg : 0 < g) :
    h/(v*g^5) * (v^2*g^4/h^2) = (v/h)/g := by field_simp

theorem triple (d g v : ℝ) (hv : 0 < v) (hd : d ≤ 1/v) :
    d*v^3*g^3 ≤ v^2*g^3 ∨ g < 0 := by
  by_cases h : g < 0
  · exact Or.inr h
  have hg : 0 ≤ g := le_of_not_gt h
  left
  calc
    _ ≤ 1/v*v^3*g^3 := by gcongr
    _ = _ := by field_simp

theorem spare : (513:ℝ)/1000+2/100 < 1 := by norm_num

#print axioms same
#print axioms primePrime
#print axioms mixed
#print axioms productError
#print axioms length
#print axioms triple
#print axioms spare

end BOC.HeightPalmchat
