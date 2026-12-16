import Mathlib

namespace BOC.AxisReed

abbrev K := ZMod 2
abbrev I := Fin 4
abbrev T := Fin 7

def V : Matrix I I K := Matrix.of fun i j => if i = j then 0 else 1

def b (t : T) (i : I) : K :=
  if i = 0 then 0 else ↑(((t.val+1) / 2^(i.val-1)) % 2)

def word (x : Bool × I) (t : T) : K :=
  if x.1 then b t 1 + b t 2 + b t 3 + b t x.2 else b t x.2

def C (t : T) : Matrix I I K := Matrix.of fun i j =>
  word (true,i) t * V i j - V i j * word (false,j) t

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000

theorem distance : ∀ x y : Bool × I, x ≠ y →
    (Finset.univ.filter fun t : T => word x t ≠ word y t).card = 4 := by
  decide +kernel

theorem square : V * V = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem full : V.rank = 4 := by
  have h := Matrix.rank_mul_le_left V V
  rw [square, Matrix.rank_one, Fintype.card_fin] at h
  exact le_antisymm (by simpa [I] using V.rank_le_card_width) h

theorem split : ∀ t : Fin 7, ∃ a b' : Fin 4, ∀ i j : Fin 4, C t i j =
    C t i a * C t b' j + C t i b' * C t a j := by
  intro t
  refine ⟨if t = 6 then 1 else 0, if t = 0 ∨ t = 5 ∨ t = 6 then 2 else 1, ?_⟩
  intro i j
  fin_cases t <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem bound (t : T) : (C t).rank ≤ 2 := by
  obtain ⟨a,b',h⟩ := split t
  let U : Matrix I (Fin 2) K := Matrix.of fun i k => if k = 0 then C t i a else C t i b'
  let W : Matrix (Fin 2) I K := Matrix.of fun k j => if k = 0 then C t b' j else C t a j
  have e : C t = U * W := by
    ext i j
    simpa [Matrix.mul_apply, Fin.sum_univ_two, U, W] using h i j
  rw [e]
  exact (Matrix.rank_mul_le_left U W).trans (by simpa using U.rank_le_card_width)

theorem failure : ∑ t : T, (C t).rank < 4 * V.rank := by
  apply lt_of_le_of_lt (Finset.sum_le_sum (s := Finset.univ) (fun t _ => bound t))
  rw [full]
  simp [T]

#print axioms distance
#print axioms square
#print axioms full
#print axioms split
#print axioms bound
#print axioms failure

end BOC.AxisReed
