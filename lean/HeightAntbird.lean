import Mathlib

namespace BOC.HeightAntbird

theorem threshold (a b : ℤ) :
    a-max 0 (a+b) = -b + min 0 (a+b) := by omega

theorem first (x y a b k : ℤ) (h : x < a-max 0 (a+b))
    (g : a-max 0 (a+b) ≤ y) (u : y-x ≤ k) :
    0 ≤ y-(-b+min 0 (a+b)) ∧ y-(-b+min 0 (a+b)) < k := by omega

theorem remainder (s a m t d z : ℝ) :
    (s*m+d)-( (s-a)*m+t-z) = a*m+d-t+z := by ring

theorem normalized (w m h v n : ℝ) (hh : 0 < h) (hv : 0 < v) (hn : 0 < n) :
    h/(2*n)*(w+m/v)*(2*n/h^2)=w/h+m/(h*v) := by
  field_simp

theorem count (w a b c : ℝ) (h : a-b ≤ w) (g : w ≤ a+b)
    (lo : c/2-b ≤ w) (hi : w ≤ c+b) :
    a-2*b ≤ c ∧ c ≤ 2*a+4*b := by constructor <;> linarith

theorem missed (p u d t z : ℝ) :
    p+d - (p-u-t-z)=u+d+t+z := by ring

theorem sign (a b : ℝ) :
    a-max 0 (a+b) = -b-max 0 (-(a+b)) := by grind

#print axioms threshold
#print axioms first
#print axioms remainder
#print axioms normalized
#print axioms count
#print axioms missed
#print axioms sign

end BOC.HeightAntbird
