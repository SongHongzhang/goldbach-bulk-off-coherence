import Mathlib

namespace BOC.HeightParrotlet

theorem transfer (a b q : ℤ) (hq : 0 ≤ q) (h : q ≤ a-b) :
    b ≤ a-q ∧ a-q ≤ a ∧ b ≤ b+q ∧ b+q ≤ a ∧ a-q+(b+q)=a+b := by omega

theorem low (k a b q : ℤ) :
    (k-a)+(k-b)-(k-(a-q))=k-(b+q) := by ring

theorem high (k a b q : ℤ) :
    (k+a)+(k+b)-(k+(a-q))=k+(b+q) := by ring

theorem balance (p r : ℤ) :
    let e := max 0 (p+r)
    r-r=0 ∧ p-e+r ≤ 0 := by dsimp; omega

theorem stepCount (a l b j : ℝ) (ha : 0 < a) (hl : 0 < l)
    (h : b ≤ j*l) (g : (j-1)*a < b) :
    b/l ≤ j ∧ j < b/a+1 := by
  constructor
  · exact (div_le_iff₀ hl).mpr h
  · exact (sub_lt_iff_lt_add).mp ((lt_div_iff₀ ha).mpr g)

#print axioms transfer
#print axioms low
#print axioms high
#print axioms balance
#print axioms stepCount

end BOC.HeightParrotlet
