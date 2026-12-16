import Mathlib

namespace BOC.HeightStint
open Matrix
abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

def leftB (t : ℤ) : Mat :=
  !![1, -t, 0, -t; -1, 2*t, -1, 2*t; t, 3, t, 2; 0, 1, 0, 1]
def rightB (t : ℤ) : Mat :=
  !![1, -1, t, 0; 0, t, -2*(t^2+1)-1, 1; -1, 0, t, 0; 0, -t, 2*(t^2+1), -1]
def marks (a b : ℤ) : Mat :=
  !![a, 0, 0, 0; 0, a, 0, 0; 0, 0, b, 0; 0, 0, 0, b]
def base (t : ℤ) : Mat :=
  !![t^2+1, -1, 0, t; 1, 1-t^2, -t, -2*t; -t, -2*t, -1, t^2-1; 0, -t, t^2+1, -1]
def cost (t : ℤ) : Mat :=
  !![1, -1, t, 0; -2, 1, 0, 0; 2*t, -t, 0, 0; 0, 0, 0, 0]

set_option maxHeartbeats 4000000

theorem inverseLeft (t : ℤ) :
    leftB t * (!![1, 0, 0, t; 0, t, 1, -2*(t^2+1); -1, -1, 0, t;
      0, -t, -1, 2*(t^2+1)+1] : Mat) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftB, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem realize (t : ℤ) :
    leftB t * marks (t^2+1) (t^2+2) * rightB t = base t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftB, marks, rightB, base, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem gram (t : ℤ) :
    base t * (base t)ᵀ = ((t^2+1)*(t^2+2)) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [base, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem change (t : ℤ) :
    leftB t * (!![1,0,0,0;0,0,0,0;0,0,-1,0;0,0,0,0] : Mat) * rightB t = cost t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftB, rightB, cost, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem energy (t : ℤ) :
    (∑ i, ∑ j, cost t i j ^ 2) = 6*(t^2+1)+1 := by
  simp [cost, Fin.sum_univ_succ]
  ring

theorem cross (t : ℤ) : (∑ i, ∑ j, base t i j * cost t i j) = 1 := by
  simp [cost, base, Fin.sum_univ_succ]
  ring

#print axioms inverseLeft
#print axioms realize
#print axioms gram
#print axioms change
#print axioms energy
#print axioms cross
end BOC.HeightStint
