import Mathlib

namespace BOC.HeightMatch

open Finset

theorem matching {ι : Type*} (a : ι → ℝ) (s t : Finset ι) (i j : ι)
    (hi : i ∈ t) (hj : j ∈ s)
    (hs : ∀ k ∈ s, k ≠ i → a i < a k)
    (ht : ∀ k ∈ t, k ≠ j → a j < a k) :
    i = j := by
  by_contra h
  exact (lt_asymm (hs j hj (Ne.symm h)) (ht i hi h))

theorem fold {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (hs : ∀ i, σ (σ i) = i) (q x : ι → ℝ) :
    (∑ i, (q i - q (σ i)) * (x (σ i) - x i)) =
      2 * ∑ i, q i * (x (σ i) - x i) := by
  let f := fun i => q i * (x (σ i) - x i)
  have e : ∀ i, (q i - q (σ i)) * (x (σ i) - x i) = f i + f (σ i) := by
    intro i
    dsimp [f]
    rw [hs]
    ring
  simp_rw [e]
  rw [sum_add_distrib, Equiv.sum_comp σ f, two_mul]

theorem columns {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (q x : ι → ℝ) :
    (∑ i, (q i * (1-x i) + q (σ.symm i) * x i)) - ∑ i, q i =
    ∑ i, q i * (x (σ i) - x i) := by
  have h : ∑ i, q (σ.symm i) * x i = ∑ i, q i * x (σ i) := by
    simpa using (Equiv.sum_comp σ.symm (fun i => q i * x (σ i)))
  rw [sum_add_distrib, h, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem both (a b x : ℝ) (h : x=0 ∨ x=1) :
    (a*(1-x))*(b*x)=0 := by rcases h with h|h <;> simp [h]

theorem edge (a b u v : ℝ) :
    (a*(1-u)+b*u)+(b*(1-v)+a*v)-(a+b)=(a-b)*(v-u) := by ring

theorem erase (a b u v : ℝ) (h : a=b ∨ u=v) :
    (a-b)*(v-u)=0 := by rcases h with h|h <;> simp [h]

theorem indicator (x : ℝ) (h : x=-1 ∨ x=0 ∨ x=1) :
    x^2 = |x| := by rcases h with h|h|h <;> norm_num [h]

theorem compare (j k a t d f r u e : ℝ) (h : j = -k*f+t-a+e)
    (g : d*(r-u) = -f) :
    j=k*d*(r-u)+t-a+e := by
  rw [h, mul_assoc k d, g]
  ring

#print axioms matching
#print axioms fold
#print axioms columns
#print axioms both
#print axioms edge
#print axioms erase
#print axioms indicator
#print axioms compare
end BOC.HeightMatch
