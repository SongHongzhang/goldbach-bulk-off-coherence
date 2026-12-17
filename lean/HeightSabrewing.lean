import Mathlib

namespace BOC.HeightSabrewing

theorem rough (s v l : ℝ) :
    s*v^2*l-s*v=s*v*(v*l-1) := by ring

theorem removeMean (s v m p : ℝ) (hv : 0 < v) :
    (s*(1+m)-p)-(s*v*m)/v=s-p := by field_simp; ring

theorem center (a b c d : ℝ) :
    (a-b)-(c-d)=(d-b)-(c-a) := by ring

theorem row (s v p : ℝ) (_hv : 0 < v) (hp : 0 < p) :
    s*v/p - (s*v^2/p)/v = 0 := by field_simp; ring

theorem shift (u r a : ℝ) :
    u+a*(1-r)=(u-a*r)+a := by ring

theorem rangeGate (u r a : ℝ) (h : u=0 ∧ r=0 ∨ u=0 ∧ r=1 ∨ u=1 ∧ r=1)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    0 ≤ u+a*(1-r) ∧ u+a*(1-r) ≤ 1 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;> linarith

theorem absAverage (a b c : ℝ) (h : |a| ≤ c) (k : |b| ≤ c) :
    |a-b| ≤ 2*c := by linarith [abs_sub a b]

#print axioms rough
#print axioms removeMean
#print axioms center
#print axioms row
#print axioms shift
#print axioms rangeGate
#print axioms absAverage

end BOC.HeightSabrewing
