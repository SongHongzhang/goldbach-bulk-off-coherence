import Mathlib

namespace BOC.BitMellin

theorem peel {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ι → ℂ) (x y : ι → ℂ) (h : ∀ i, x i*y i = 1) :
    (∑ i ∈ s, ∑ j ∈ s, x i*y j*a i j) - (∑ i ∈ s, a i i) =
    ∑ i ∈ s, ∑ j ∈ s.erase i, x i*y j*a i j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase s (fun j => x i*y j*a i j) hi, h, one_mul]
  abel

theorem expand {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (c d : ι → ℂ) (a : ι → κ → ℂ) (w : κ → ℂ) :
    (∑ k ∈ t, w k * (∑ i ∈ s, c i * a i k) * (∑ j ∈ s, d j * a j k)) =
      ∑ i ∈ s, ∑ j ∈ s, c i*d j*(∑ k ∈ t, w k*a i k*a j k) := by
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem pair {K : Type*} [Field K] {x y z w : K}
    (hs : x+y=z+w) (hp : x*y=z*w) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  have h : (x-z)*(x-w)=0 := by linear_combination x*hs - hp
  rcases mul_eq_zero.mp h with h|h
  · left
    exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
  · right
    exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩

theorem collision {K : Type*} [Field K] [DecidableEq K] (x y z w : K) :
    (if x+y=z+w ∧ x*y=z*w then 1 else 0 : ℕ) ≤
      (if x=z ∧ y=w then 1 else 0) + (if x=w ∧ y=z then 1 else 0) := by
  by_cases h : x+y=z+w ∧ x*y=z*w
  · rw [ite_eq_left h]
    rcases pair h.1 h.2 with j|j <;> rw [ite_eq_left j] <;> omega
  · simp [h]

theorem prune {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∑ i ∈ s, u i ^ 2)^2 ≤ s.card * ∑ i ∈ s, u i ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => u i ^ 2)
  simpa [← pow_mul] using h

theorem mass {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i)^2 ≤
      (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s u v

theorem zeroMode {M N A B C D : ℂ} (h : M ≠ 0)
    (p : N*D=M*C-A*B) : N/M*D=C-A*B/M := by
  field_simp
  linear_combination p

#print axioms peel
#print axioms expand
#print axioms pair
#print axioms collision
#print axioms prune
#print axioms mass
#print axioms zeroMode
end BOC.BitMellin
