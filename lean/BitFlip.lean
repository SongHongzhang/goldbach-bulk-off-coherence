import Mathlib

namespace BOC.BitFlip
open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem mirror (n x z e : G) : n - (x + z) = (e-x) + (n-e-z) := by abel

theorem pair (a b t : ℝ) :
    t*a*b = ((a+t*b)/2)^2 - ((a-t*b)/2)^2 := by
  ring

theorem total (a b t : ℝ) (ht : t*t = 1) :
    ((a+t*b)/2)^2 + ((a-t*b)/2)^2 = (a^2 + b^2)/2 := by
  linear_combination b^2/2 * ht

theorem average (f g : G → ℝ) (σ : G → G) (d : G)
    (he : Equiv.Perm G) (h : ∀ x, σ (he x) - he x = -(σ x - x))
    (hs : ∀ x, σ x - x = d ∨ σ x - x = -d) :
    2 * (∑ z : G, ∑ x : G, f (x+z)*g (σ x+z)) =
      (Fintype.card G : ℝ) * ∑ y : G, f y*(g (y+d)+g (y-d)) := by
  let A := fun d : G => ∑ y : G, f y * g (y+d)
  have hx (x : G) : (∑ z : G, f (x+z)*g (σ x+z)) = A (σ x - x) := by
    unfold A
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z => ?_
    change f (x+z)*g (σ x+z) = f (x+z)*g (x+z+(σ x-x))
    rw [show x + z + (σ x - x) = σ x + z by abel]
  rw [sum_comm]
  simp_rw [hx]
  rw [two_mul]
  conv_lhs => lhs; rw [← Equiv.sum_comp he (fun x => A (σ x - x))]
  rw [← sum_add_distrib]
  trans ∑ _x : G, ∑ y : G, f y * (g (y+d)+g (y-d))
  · refine sum_congr rfl fun x _ => ?_
    rw [h]
    rcases hs x with e | e
    · simp only [e,A,sub_eq_add_neg,mul_add,sum_add_distrib]
      exact add_comm _ _
    · simp only [e,A,neg_neg,sub_eq_add_neg,mul_add,sum_add_distrib]
  · simp

variable {I : Type*} [Fintype I]

omit [AddCommGroup G] in
theorem diagonal [DecidableEq I] (u v : I → ℝ) (w : I → G → ℝ) (σ : G → G)
    (sign : I → ℝ)
    (ho : ∀ i j, ∑ x, w i x*w j x = if i = j then (Fintype.card G : ℝ) else 0)
    (he : ∀ i x, w i (σ x) = sign i * w i x) :
    (∑ x, (∑ i, u i*w i x) * ∑ j, v j*w j (σ x)) =
      ∑ i, u i * v i * sign i * Fintype.card G := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ j, u i * v j * sign j * ∑ x, w i x * w j x := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [he]; ring
    _ = _ := by simp [ho]

#print axioms mirror
#print axioms pair
#print axioms total
#print axioms average
#print axioms diagonal
end BOC.BitFlip
