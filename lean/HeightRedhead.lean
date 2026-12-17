import Mathlib

namespace BOC.HeightRedhead

open Matrix

def rot : Matrix (Fin 2) (Fin 2) ℤ := !![3, -4; 4, 3]

theorem gram : rot.transpose * rot = !![25, 0; 0, 25] := by decide

theorem smith :
    !![(-1:ℤ), 1; -4, 3] * rot * !![1, -7; 0, 1] = !![1, 0; 0, 25] := by decide

theorem upper :
    !![(1:ℤ), 0; 5, -1] * !![5, 1; 0, 5] * !![0, 1; 1, -5] =
    !![1, 0; 0, 25] := by decide

theorem flip (b c j : ℝ) :
    (1-j)*b+j*c-b = (c-b)*j := by ring

theorem budget (a b d s : ℝ) :
    (d+b-s)-(d+a)= -(s+(a-b)) := by ring

theorem clamp (a b : ℝ) :
    |max 0 a-max 0 b| ≤ |a-b| := by grind

#print axioms gram
#print axioms smith
#print axioms upper
#print axioms flip
#print axioms budget
#print axioms clamp

end BOC.HeightRedhead
