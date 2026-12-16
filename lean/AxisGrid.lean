import Mathlib

namespace BOC.AxisGrid
open Finset

theorem defect {a d g : ℕ} (hg : g ≤ d) :
    min a (d-g) + g = min (a+g) d := by omega

theorem small {a d g : ℕ} (hg : g ≤ d) (h : d ≤ a) :
    min a (d-g) + g ≤ a := by omega

theorem surplus {a d g : ℕ} (hg : g ≤ d) (ha : a ≤ d) :
    min a (d-g) + g = a + min (d-a) g := by omega

theorem convolution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (P U : Finset G) :
    ∑ s : G, ∑ p ∈ P, (if p+s ∈ U then 1 else 0 : ℕ) = P.card * U.card := by
  classical
  rw [sum_comm]
  have hx (p : G) : (∑ s : G, (if p+s ∈ U then 1 else 0 : ℕ)) = U.card := by
    refine (Equiv.sum_comp (Equiv.addLeft p) (fun x => if x ∈ U then (1:ℕ) else 0)).trans ?_
    simp
  simp_rw [hx]
  simp

theorem chord {g b m : ℕ} (hg : g ≤ m) :
    g * min b m ≤ m * min b g := by
  rcases le_total g b with h | h
  · rw [min_eq_right h, mul_comm m]
    exact Nat.mul_le_mul_left _ (min_le_right b m)
  · rw [min_eq_left h, min_eq_left (h.trans hg)]
    exact Nat.mul_le_mul_right _ hg

theorem mass {ι : Type*} (S : Finset ι) (g : ι → ℕ) (m b U : ℕ)
    (hm : 0 < m) (hb : ∀ i ∈ S, g i ≤ m) (ht : ∑ i ∈ S, g i = m*U) :
    U * min b m ≤ ∑ i ∈ S, min b (g i) := by
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc, ← ht, sum_mul, mul_sum]
  exact sum_le_sum fun i hi => chord (hb i hi)

theorem upper {ι : Type*} (S : Finset ι) (g : ι → ℕ) (b : ℕ) :
    ∑ i ∈ S, min b (g i) ≤ S.card*b := by
  simpa using sum_le_sum (s := S) (f := fun i => min b (g i)) (g := fun _ => b)
    (fun i _ => min_le_left b (g i))

theorem transfer {u n c m b r : ℝ} (hb : 0 ≤ b)
    (hm : 0 < m) (hu : c*n ≤ u) (h : u * min b m ≤ r) (he : r < c*n*m) :
    b < m ∧ c*n*b ≤ r := by
  have lt : b < m := by
    by_contra! hh
    rw [min_eq_right hh] at h
    nlinarith
  rw [min_eq_left lt.le] at h
  refine ⟨lt, ?_⟩
  nlinarith

#print axioms defect
#print axioms small
#print axioms surplus
#print axioms convolution
#print axioms chord
#print axioms mass
#print axioms upper
#print axioms transfer

end BOC.AxisGrid
