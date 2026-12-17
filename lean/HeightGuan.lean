import Mathlib

namespace BOC.HeightGuan

theorem splitRank (x y r : ℕ) (h : x+y ≤ r) : x ≤ r/2 ∨ y ≤ r/2 := by omega

theorem choice (a b g : ℤ) (h : g ≤ b) :
    max 0 (a+g)+max 0 (b-g)=max (max 0 (a+b)) (b-g) := by omega

theorem plenty (a b g : ℤ) (hg : b ≤ g) :
    max (max 0 (a+b)) (b-g)=max 0 (a+b) := by omega

theorem room (a b d k c : ℤ) (hd : 0 ≤ d) (hc : 2*c ≤ k)
    (hb : b ≤ d*c) (ha : 0 ≤ d*(k-c)+a) :
    max 0 (a+b) ≤ d*(k-c)+a := by
  exact max_le ha (by nlinarith)

theorem partialMove (a b v u : ℤ) (hx : 0 ≤ u) (hv : 0 ≤ v) (h : v ≤ a-b) :
    b ≤ a+u-v ∧ b ≤ b+v ∧ b+v ≤ a+u ∧ a+u-v+(b+v)=a+u+b := by omega

theorem odd (r : ℕ) : (2*r+1)/2=(2*r)/2 := by omega

#print axioms splitRank
#print axioms choice
#print axioms plenty
#print axioms room
#print axioms partialMove
#print axioms odd

end BOC.HeightGuan
