import Mathlib

namespace BOC.HeightGrebe

theorem fourEdges (p q r s u m δ : ℤ)
    (hp : p % 3 ≠ 0) (hr : r % 3 ≠ 0) (hu : u % 3 ≠ 0)
    (hd : δ % 3 ≠ 0) (a : p + q = m) (b : r + q = m + δ)
    (c : r + s = m) (d : u + s = m + δ) : False := by
  have : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases this with h | h <;> omega

theorem threeEdges (p q r s m δ : ℤ)
    (hp : p % 3 ≠ 0) (hq : q % 3 ≠ 0)
    (hr : r % 3 ≠ 0) (hs : s % 3 ≠ 0) (hd : δ % 3 ≠ 0)
    (a : p + q = m) (b : r + q = m + δ)
    (c : r + s = m) : m % 3 = 0 := by
  omega

theorem wedge (p q r m δ : ℤ)
    (hp : p % 3 ≠ 0) (hq : q % 3 ≠ 0) (hr : r % 3 ≠ 0)
    (hd : δ % 3 ≠ 0) (a : p + q = m) (b : r + q = m + δ) :
    m % 3 = 0 ∨ (m + δ) % 3 = 0 := by
  omega

open Matrix
variable {R : Type*} [CommRing R]

theorem outerOne (t : R) :
    !![1, 0; -t, 1] * !![1, 0; t, 1] = (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem outerShift (t : R) :
    !![0, 1; -1, t] * !![t, 0; 1, t] * !![1, -t; 0, 1] =
      !![1, 0; 0, t^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]

theorem ends (x y z u v : ℤ) :
    (x + y + z + 2*(u+v)) - (y+2*v) - (y+2*v+z) =
    (x+z+2*u+v) - (y+z+u+2*v) + u - v := by ring

theorem loss (x y z u v : ℤ) :
    (x+y+z+2*(u+v)) - (x+z+2*u+v) = y+v ∧
    (x+y+z+2*(u+v)) - (y+z+u+2*v) = x+u := by constructor <;> ring

theorem localDifference (x y z u v s : R) :
    (x+z+2*u+v + y*s + v*s^2) - (y+z+u+2*v + x*s + u*s^2) =
    (1-s)*((x+z+2*u+v) - (y+z+u+2*v) + s*(u-v)) := by ring

#print axioms fourEdges
#print axioms threeEdges
#print axioms wedge
#print axioms outerOne
#print axioms outerShift
#print axioms ends
#print axioms loss
#print axioms localDifference
end BOC.HeightGrebe
