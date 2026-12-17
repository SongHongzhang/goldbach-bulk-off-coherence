import Mathlib

namespace BOC.HeightNeedletail

theorem fee (a b c v : ℤ) :
    c+(a-c-v)-max (a-b) 0 =
    max c (a-b)-max (a-b) 0+(min (a-c) b-v) := by omega

theorem waste (a b c : ℤ) (hc : 0 ≤ c) :
    0 ≤ max c (a-b)-max (a-b) 0 ∧ max c (a-b)-max (a-b) 0 ≤ c := by omega

theorem noFill (e v : ℤ) (hv : v ≤ e) : 2*(e-v)-(e-v) = e-v ∧ 0 ≤ e-v := by omega

theorem dual (a b x y : ℤ) : (b-y)-(a-x) = (b-a)+(x-y) := by omega

theorem tree (x y : ℕ) (h : y < x) : x+y-1 ≤ 2*x := by omega

theorem avoid (m c a b y : ℝ) (hm : 0 ≤ m) (hs : a+b=m-c)
    (hc : c ≤ m/32) (hd : b-a ≤ m/16) (hy : y ≤ m/16) :
    m-a+y ≤ 5*m/8 := by linarith

theorem decay : (5/8:ℚ)^2 < 1/2 := by norm_num

theorem excess (a b ia ib ia' ib' r s : ℝ)
    (ha : ia ≤ ia'+s) (hb : ib ≤ ib'+s)
    (h : ib'-ia' ≤ b-a) :
    max ia (ib-(b-a))+r ≤ ia'+s+r := by
  rcases le_total ia (ib-(b-a)) with h1|h1
  · rw [max_eq_right h1]; linarith
  · rw [max_eq_left h1]; linarith

#print axioms fee
#print axioms waste
#print axioms noFill
#print axioms dual
#print axioms tree
#print axioms avoid
#print axioms decay
#print axioms excess

end BOC.HeightNeedletail
