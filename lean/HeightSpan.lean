import Mathlib

namespace BOC.HeightSpan

open Finset Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

open scoped Classical

theorem step (U U' : Submodule K V) (T : Submodule K W)
    (A B : V →ₗ[K] W) (hA : ∀ v ∈ U, A v ∈ T)
    (hB : ∀ v ∈ U', B v ∈ T) (x : V) (hx : x ∈ U) :
    (if U=U' then B x else A x) ∈ T := by
  split
  · next he => exact hB x (he ▸ hx)
  · exact hA x hx

theorem annihilate (A : V →ₗ[K] K) (s : Set V) (h : ∀ v ∈ s, A v=0)
    (x : V) (hx : x ∈ Submodule.span K s) : A x = 0 := by
  have hs : Submodule.span K s ≤ LinearMap.ker A := Submodule.span_le.mpr h
  exact hs hx

theorem jump [FiniteDimensional K V] (U T : Submodule K V)
    (h : U ≤ T) (hn : U ≠ T) : finrank K U + 1 ≤ finrank K T :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h hn)

theorem increments (a : ℕ → ℕ) (h : Monotone a) (n : ℕ) :
    (∑ i ∈ range n, if a i = a (i+1) then 0 else 1) ≤ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have ht : a n ≤ a (n+1) := h (Nat.le_succ n)
    split <;> omega

theorem budget {ι κ : Type*} [Fintype ι] [Fintype κ] (b : ι → κ → ℕ)
    (d : κ → ℕ) (v : ℕ) (h : ∀ i, v ≤ ∑ j, b i j)
    (g : ∀ j, ∑ i, b i j ≤ d j) :
    Fintype.card ι*v ≤ ∑ j, d j := by
  calc
    _ = ∑ _ : ι, v := by simp
    _ ≤ ∑ i, ∑ j, b i j := sum_le_sum fun i _ => h i
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum fun j _ => g j

theorem suffix (m l u k e : ℕ) (hk : k < l) (hl : l ≤ u) (hu : u ≤ m)
    (he : u-l < e) :
    k+(l-1-k) < l ∧ u ≤ k+e+(l-1-k) ∧ k+(m-l+1)+(l-1-k)=m := by omega

theorem gap (m l u e : ℕ) (hl : l ≤ u) (hu : u ≤ m)
    (he : e ≤ u-l) : m-u+1 ≤ m-l+1-e := by omega

theorem fixed (s m : ℕ) (h : 2*m=s*(s-1)) (hs : 2 ≤ s) :
    s^2 ≤ 4*m := by
  rw [Nat.mul_sub, mul_one] at h
  have : 2*s ≤ s*s := Nat.mul_le_mul_right s hs
  rw [sq]
  omega

theorem margin (q v w : ℝ) (hq : 0 < q) (h : 10*q ≤ w*v) :
    8*q - 2*w*v < -10*q := by linarith

theorem high (q x : ℝ) (hq : 0 < q) (h : 0 ≤ x) : 6*q ≤ 8*q+2*x := by linarith

#print axioms step
#print axioms annihilate
#print axioms jump
#print axioms increments
#print axioms budget
#print axioms suffix
#print axioms gap
#print axioms fixed
#print axioms margin
#print axioms high

end BOC.HeightSpan
