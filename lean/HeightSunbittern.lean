import Mathlib

namespace BOC.HeightSunbittern

theorem smaller (x y e b : ℕ) (hx : x+y > max e b) :
    b-y < x ∧ e-x < y ∨ x > e ∨ y > b := by omega

theorem fixed (x y a b : ℕ)
    (hx : x+y > max a b) (h : x ≤ a) (k : y ≤ b)
    (h1 : x ≤ b-y ∨ y ≤ a-x) : False := by omega

theorem floor (x y e b s t n l c : ℤ)
    (h : x+y > max e b) (htot : e+b=3*n-l-c)
    (hper : x+y ≤ n+c+s+t) :
    n-l-3*c < 2*(s+t) := by omega

theorem inject (n r j : ℤ) (hn : 99*n ≤ 100*r)
    (hj : 100*j ≤ 201*n) (h : 0 ≤ n) : j ≤ 3*r := by omega

theorem ratio (x r n : ℝ) (hx : x ≤ 3*n/5)
    (hr : 99*n ≤ 100*r) (hn : 0 ≤ n) : x ≤ 61*r/100 := by linarith

theorem small : 27*(61/100:ℚ)^7 < 1 := by norm_num

theorem margin : (5/2:ℚ) < 9*(3/5)*(1/2) := by norm_num

theorem degree : (9:ℕ)+3*9=36 := by norm_num

#print axioms smaller
#print axioms fixed
#print axioms floor
#print axioms inject
#print axioms ratio
#print axioms small
#print axioms margin
#print axioms degree

end BOC.HeightSunbittern
