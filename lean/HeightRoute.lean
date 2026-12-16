import Mathlib

namespace BOC.HeightRoute

open Finset
variable {ι : Type*} [Fintype ι]

def mark (b : Bool) (j s : ℕ) := if j < s then b else !b

theorem mark_twice (j s : ℕ) (b : Bool) :
    mark (mark b j s) j s = b := by
  unfold mark
  split <;> simp

def shift (a : ι → ℕ) (s : ℕ) : (ι → Bool) ≃ (ι → Bool) where
  toFun h i := mark (h i) (a i) s
  invFun h i := mark (h i) (a i) s
  left_inv h := by funext i; exact mark_twice _ _ _
  right_inv h := by funext i; exact mark_twice _ _ _

theorem balance {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → (β ≃ β)) (b : β) :
    ∑ t : β, ∑ j : α, (if f j t = b then 1 else 0 : ℕ) = Fintype.card α := by
  rw [sum_comm]
  simp_rw [← Equiv.eq_symm_apply]
  simp

theorem down (e : ℕ → ℕ) (he : Monotone e) (x y : ι → ℕ)
    (h : ∀ i, x i ≤ y i) (k : ℕ) (hy : ∑ i, e (y i) ≤ k) :
    ∑ i, e (x i) ≤ k :=
  le_trans (sum_le_sum fun i _ => he (h i)) hy

theorem triangular {K : Type*} [Field K] (x y : ι → ℕ)
    (b : ι → ℕ → ℕ → K) (hb : ∀ i j k, k < j → b i j k = 0)
    (h : ∏ i, b i (x i) (y i) ≠ 0) : ∀ i, x i ≤ y i := by
  intro i
  by_contra! hn
  exact h (prod_eq_zero (mem_univ i) (hb i _ _ hn))

theorem perturbed (p e k x : ℕ) (he : e ≤ k) :
    p^e + p^(k+1)*x = p^e * (1 + p*(p^(k-e)*x)) := by
  rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
  rw [show e+1+(k-e)=k+1 by omega]

theorem scalarUnit (p x : ℕ) (hp : 1 < p) : (1+p*x)%p = 1 := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

theorem route (a b d r z w : ℝ)
    (h : (1+a+b)*(r+d)-w ≤ z+a*r+b*r+d) : (a+b)*d+r-w ≤ z := by
  linarith

theorem cover (f : ι → ℝ) (u : ℝ) (h : ∀ i, f i ≤ u) :
    ∑ i, f i ≤ Fintype.card ι * u := by
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem collapse (a b x y : ℝ) : (x+a+b)-(y+a+b) = x-y := by ring

#print axioms mark_twice
#print axioms balance
#print axioms down
#print axioms triangular
#print axioms perturbed
#print axioms scalarUnit
#print axioms route
#print axioms cover
#print axioms collapse

end BOC.HeightRoute
