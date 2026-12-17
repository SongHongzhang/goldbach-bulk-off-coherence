import Mathlib

namespace BOC.HeightSnowcock

theorem selector (a b c : ℝ) :
    b*c+a*(1-c)-a=(b-a)*c := by ring

theorem overlap (a b c : ℝ) :
    b*c+a*(1-c)-a=b*(1-a)*c-a*(1-b)*c := by ring

theorem center (w a c s : ℝ) :
    (w-a*c)-(w-s*c)=(s-a)*c := by ring

theorem complement (m a n b : ℤ) (ha : a ∣ m) (hb : b ∣ n) :
    (m/a)*a*(n/b)*b=m*n := by
  rw [Int.ediv_mul_cancel ha, mul_assoc, Int.ediv_mul_cancel hb]

theorem exponent (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    (1-i)+(1-j)=0 ↔ i=1 ∧ j=1 := by omega

theorem intervals (a b : ℝ) (ha : a ≤ 3/4) (hb : b ≤ 1/2) :
    a+b/2 ≤ 1 ∧ 2*(9/10:ℝ)-1-a ≥ 1/20 := by constructor <;> linarith

theorem budget (x y z e : ℝ) (h : x ≥ -(y-z+1/2304)) (he : |e| ≤ 1/2304) :
    -(1:ℝ)/1152 ≤ y-z+x+e := by
  rw [abs_le] at he
  linarith

#print axioms selector
#print axioms overlap
#print axioms center
#print axioms complement
#print axioms exponent
#print axioms intervals
#print axioms budget

end BOC.HeightSnowcock
