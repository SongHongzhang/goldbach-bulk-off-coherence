import Mathlib

namespace BOC.HeightMeet

open Finset
variable {K I J R S : Type*} [Field K]

theorem cross [Fintype R] [Fintype S]
    (x : I → J → K) (u : I → R → K) (v : J → S → K)
    (i₀ : R → I) (j₀ : S → J)
    (hl : ∀ i j, x i j = ∑ a, u i a * x (i₀ a) j)
    (hr : ∀ i j, x i j = ∑ b, x i (j₀ b) * v j b) (i : I) (j : J) :
    x i j = ∑ a, ∑ b, u i a * x (i₀ a) (j₀ b) * v j b := by
  rw [hl i j]
  apply sum_congr rfl
  intro a _
  rw [hr (i₀ a) j, mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem tensorSpan [Fintype R] [Fintype S]
    (x : I → J → K) (u : I → R → K) (v : J → S → K)
    (i₀ : R → I) (j₀ : S → J)
    (hl : ∀ i j, x i j = ∑ a, u i a * x (i₀ a) j)
    (hr : ∀ i j, x i j = ∑ b, x i (j₀ b) * v j b)
    (h : ∀ a b, x (i₀ a) (j₀ b) = 0) : x = 0 := by
  funext i j
  rw [cross x u v i₀ j₀ hl hr]
  simp [h]

omit [Field K] in
theorem free (c : I → J → R → S → K)
    (h₁ : ∀ i j r s a, c i j r s = c a j r s)
    (h₂ : ∀ i j r s a, c i j r s = c i a r s)
    (h₃ : ∀ i j r s a, c i j r s = c i j a s)
    (h₄ : ∀ i j r s a, c i j r s = c i j r a)
    (i a : I) (j b : J) (r d : R) (s e : S) : c i j r s = c a b d e := by
  rw [h₁ i j r s a, h₂ a j r s b, h₃ a b r s d, h₄ a b d s e]

theorem agree (i j k : I) [DecidableEq I] :
    (if i=j ∧ j=k then (1:ℕ) else 0) =
    (if i=k ∧ j=k then 1 else 0) := by
  by_cases h : j=k
  · simp [h]
  · simp [h]

theorem meet (A B : R → Submodule K (I → K)) (x : I → K) :
    (∀ r, x ∈ A r ∧ x ∈ B r) ↔ x ∈ (⨅ r, A r) ⊓ (⨅ r, B r) := by
  simp [Submodule.mem_inf, Submodule.mem_iInf, forall_and]

theorem pivot (u v : I → K) (w : I → I → K) (p : I) (h : u p ≠ 0)
    (e : ∀ i j, w i j = u i * v j) (j : I) :
    w p j / u p = v j := by rw [e]; field_simp

theorem dimension (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    d * 3^n < d * 5^n := by
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) hn.ne') hd

theorem power (a b n : ℕ) (h : a < b) (hn : 0 < n) :
    a^n < b^n := Nat.pow_lt_pow_left h hn.ne'

theorem nullity (ambient p q x y : ℕ)
    (ha : p+x=ambient) (hb : q+y=ambient) (hr : q ≤ p) : x ≤ y := by omega

#print axioms cross
#print axioms tensorSpan
#print axioms free
#print axioms agree
#print axioms meet
#print axioms pivot
#print axioms dimension
#print axioms power
#print axioms nullity

end BOC.HeightMeet
