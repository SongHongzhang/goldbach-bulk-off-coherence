import Mathlib

namespace BOC.HeightBaza
open Finset

open Matrix

theorem rowProjection {I : Type} [Fintype I] [DecidableEq I]
    (B : I → ℤ) (A : Matrix I I ℤ) (x y : I) :
    (diagonal B * A) x y = B x * A x y := by simp

theorem separate {I : Type} [Fintype I] [DecidableEq I]
    (B : I → ℤ) (A : Matrix I I ℤ)
    (h : ∀ i j, A i j ≠ 0 → B i = 0) :
    diagonal B * A = 0 := by
  ext i j
  rw [rowProjection]
  by_cases e : A i j = 0
  · simp [e]
  · simp [h i j e]

theorem centered (p : ℝ) (hp : 1 < p) :
    -(-1)/(p-1) = (p-1)/(p-1)^2 := by
  have : 0 < p-1 := by linarith
  field_simp

theorem kills (p : ℝ) (hp : 1 < p) :
    1 + (1-p)/(p-1) = 0 := by
  have : 0 < p-1 := by linarith
  field_simp
  ring

theorem pairSum (S : Finset ℕ) (f : ℕ → ℝ) (p : ℕ)
    (h : p ∈ S) (hf : f p = -1) :
    ∑ d ∈ S.powerset, ∏ i ∈ d, f i = 0 := by
  rw [← Finset.prod_one_add]
  exact Finset.prod_eq_zero h (by simp [hf])

theorem localExpansion (p b : ℝ) :
    (p*b-1)/(p-1)^2 = (p/(p-1)^2)*b - 1/(p-1)^2 := by ring

theorem common (n m a b : ℝ) :
    n*a-m*b = (n-m)*a + m*(a-b) := by ring

theorem twoTables (X Y s a b e d : ℝ)
    (hx : X = s*a + e) (hy : Y = s*b + d) :
    (X-Y) - s*(a-b) = e-d := by rw [hx,hy]; ring

theorem complement (C R U T f : ℝ) :
    (C - R - ((1-f)*U-T)) + (R-f*U) = C-(U-T) := by ring

#print axioms rowProjection
#print axioms separate
#print axioms centered
#print axioms kills
#print axioms pairSum
#print axioms localExpansion
#print axioms common
#print axioms twoTables
#print axioms complement

end BOC.HeightBaza
