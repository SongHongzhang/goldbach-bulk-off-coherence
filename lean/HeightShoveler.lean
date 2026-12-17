import Mathlib

namespace BOC.HeightShoveler

theorem gap (a : ℝ) : (7/8+a/8)-(7/8-a/8)=a/4 := by ring

theorem orient (a : ℝ) : 4*|(7/8+a/8)-(7/8-a/8)|=|a| := by
  rw [gap, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
  ring

theorem erase (p q : ℕ) : p+q-2*min p q = (p-q)+(q-p) := by omega

theorem common (b t : ℕ) (h : 2*t ≤ b) :
    2*(b/2-t) + 2*t = 2*(b/2) ∧ b/2-t ≤ 4*b-2*t := by omega

theorem signs (l r : ℤ) :
    (3-r)-(3-l)=l-r := by ring

theorem recover (u v : ℝ) : (u-(-u))/2=v ↔ u=v := by
  constructor <;> intro h <;> linarith

theorem lose (x b : ℤ) : (-x*b)^2=(x*b)^2 := by ring

theorem split (a b c d : ℤ) (h : a+b=c+d) :
    a-b-c+d=2*(a-c) := by linarith

theorem directed (h r s d : ℝ) :
    h*((4*r-d)-(4*s-d))=4*h*(r-s) := by ring

#print axioms gap
#print axioms orient
#print axioms erase
#print axioms common
#print axioms signs
#print axioms recover
#print axioms lose
#print axioms split
#print axioms directed

end BOC.HeightShoveler
